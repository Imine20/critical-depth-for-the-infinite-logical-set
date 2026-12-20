module

public import Depth.AppKMarker
public import Depth.ShorExactDistance
public import Depth.ShorPhysicalXLogical

@[expose] public section
noncomputable section

set_option maxHeartbeats 2000000

namespace CriticalDepth.Delayed

open Matrix Manuscript ReviewV2 Arithmetic
open scoped BigOperators Kronecker ENat

/-!
# Padding a code on an arbitrary subset of qubits

The padded coordinates have a specified computational string. Compression
of any Pauli to this slice factors into its data Pauli and a scalar.
-/

variable {m n : ℕ}

def sites (f : Fin m ↪ Fin n) := Finset.univ.map f

theorem mem_sites (f : Fin m ↪ Fin n) (s : Fin n) :
    s ∈ sites f ↔ ∃ i, f i = s := by simp [sites]

def place (f : Fin m ↪ Fin n) (c : QubitBasis n) (x : QubitBasis m) : QubitBasis n :=
  Function.extend f x c

theorem place_at (f : Fin m ↪ Fin n) (c : QubitBasis n) (x : QubitBasis m) (i : Fin m) :
    place f c x (f i) = x i := f.injective.extend_apply x c i

theorem place_off (f : Fin m ↪ Fin n) (c : QubitBasis n) (x : QubitBasis m)
    {i : Fin n} (hi : i ∉ sites f) : place f c x i = c i :=
  Function.extend_apply' x c i ((mem_sites f i).not.mp hi)

theorem place_injective (f : Fin m ↪ Fin n) (c : QubitBasis n) :
    Function.Injective (place f c) := by
  intro x y he
  funext i
  simpa only [place_at] using congrFun he (f i)

def pad (f : Fin m ↪ Fin n) (c : QubitBasis n) : Matrix (QubitBasis n) (QubitBasis m) ℂ :=
  fun x y => if place f c y = x then 1 else 0

theorem pad_left (f : Fin m ↪ Fin n) (c : QubitBasis n) {ι : Type*}
    (X : Matrix (QubitBasis m) ι ℂ) (x : QubitBasis m) (i : ι) :
    (pad f c * X) (place f c x) i = X x i := by
  simp [Matrix.mul_apply,pad,(place_injective f c).eq_iff]

theorem pad_right (f : Fin m ↪ Fin n) (c : QubitBasis n) {ι : Type*}
    (X : Matrix ι (QubitBasis n) ℂ) (i : ι) (x : QubitBasis m) :
    (X * pad f c) i x = X i (place f c x) := by
  simp [Matrix.mul_apply,pad]

theorem pad_star_entry (f : Fin m ↪ Fin n) (c : QubitBasis n) {ι : Type*}
    (X : Matrix (QubitBasis n) ι ℂ) (x : QubitBasis m) (i : ι) :
    ((pad f c).conjTranspose * X) x i = X (place f c x) i := by
  simp [Matrix.mul_apply,pad,apply_ite star]

theorem pad_isometry (f : Fin m ↪ Fin n) (c : QubitBasis n) :
    (pad f c).conjTranspose * pad f c = 1 := by
  ext x y
  rw [pad_star_entry]
  simp [pad,(place_injective f c).eq_iff,Matrix.one_apply,eq_comm]

abbrev QCode (n : ℕ) := Code n (fun _ => 2) 2 1

def padCode (f : Fin m ↪ Fin n) (c : QubitBasis n) (C : QCode m) : QCode n where
  encoding := pad f c * C.encoding
  isometry := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc C.encoding.conjTranspose,
      pad_isometry, Matrix.mul_one,C.isometry]

theorem pad_sector (f : Fin m ↪ Fin n) (c : QubitBasis n) (C : QCode m)
    {T : Finset (Fin n)} {s : Fin 2} (hoff : ∀ i ∈ T, i ∉ sites f)
    (hc : ∀ i ∈ T, c i = s) : Sector T s (padCode f c C).encoding := by
  intro x l hx i hi
  by_contra hn
  have hn' (y) : place f c y ≠ x := by
    intro h
    apply hn
    rw [← h,place_off _ _ _ (hoff i hi),hc i hi]
  exact hx (by simp [padCode,Matrix.mul_apply,pad,hn'])

def liftWord (f : Fin m ↪ Fin n) (p : Fin m → SinglePauli) : Fin n → SinglePauli :=
  Function.extend f p (fun _ => .I)

theorem lift_at (f : Fin m ↪ Fin n) (p : Fin m → SinglePauli) (i : Fin m) :
    liftWord f p (f i) = p i := f.injective.extend_apply p _ _

theorem lift_off (f : Fin m ↪ Fin n) (p : Fin m → SinglePauli)
    {i : Fin n} (hi : i ∉ sites f) : liftWord f p i = .I :=
  Function.extend_apply' p _ i ((mem_sites f i).not.mp hi)

theorem lift_weight (f : Fin m ↪ Fin n) (p : Fin m → SinglePauli) :
    (pauliSupport (liftWord f p)).card = (pauliSupport p).card := by
  have h : pauliSupport (liftWord f p) = (pauliSupport p).map f := by
    ext i
    by_cases hi : i ∈ sites f
    · obtain ⟨j, rfl⟩ := (mem_sites _ _).mp hi
      simp [pauliSupport, lift_at]
    · have h : ¬ ∃ j, f j = i := (mem_sites f i).not.mp hi
      simp [pauliSupport, lift_off f p hi,Finset.mem_map]
      exact fun j _ e => h ⟨j,e⟩
  rw [h,Finset.card_map]

theorem restrict_weight (f : Fin m ↪ Fin n) (p : Fin n → SinglePauli) :
    (pauliSupport (p ∘ f)).card ≤ (pauliSupport p).card := by
  rw [← Finset.card_map (f := f)]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩

theorem pad_pauli (f : Fin m ↪ Fin n) (c : QubitBasis n) (p : Fin n → SinglePauli) :
    ∃ z : ℂ, (pad f c).conjTranspose * pauliMatrix 0 p * pad f c =
      z • pauliMatrix 0 (p ∘ f) := by
  refine ⟨∏ i ∈ (sites f)ᶜ, (p i).matrix (c i) (c i),?_⟩
  ext x y
  rw [pad_right,pad_star_entry,pauliMatrix, Matrix.smul_apply, smul_eq_mul]
  simp only [pauliMatrix, Fin.val_zero, pow_zero, one_mul,Function.comp_apply]
  rw [← Finset.prod_mul_prod_compl (sites f), mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    simp only [place_off f c _ (Finset.mem_compl.mp hi)]
  · simp only [sites,Finset.prod_map,place_at]

/-- Conditions on the unused factors that make the full Pauli preserve the slice. -/
def FixesPadding (f : Fin m ↪ Fin n) (c : QubitBasis n) (p : Fin n → SinglePauli) : Prop :=
  ∀ i ∉ sites f, p i = .I ∨ (p i = .Z ∧ c i = 0)

theorem pad_intertwines (f : Fin m ↪ Fin n) (c : QubitBasis n) (p : Fin n → SinglePauli)
    (h : FixesPadding f c p) :
    pauliMatrix 0 p * pad f c = pad f c * pauliMatrix 0 (p ∘ f) := by
  ext x y
  rw [pad_right]
  by_cases hx : ∀ i ∉ sites f, x i = c i
  · let v : QubitBasis m := fun i => x (f i)
    have he : x = place f c v := by
      funext i
      by_cases hi : i ∈ sites f
      · obtain ⟨u, rfl⟩ := (mem_sites _ _).mp hi
        exact (place_at f c v u).symm
      · exact (hx i hi).trans (place_off _ _ _ hi).symm
    rw [he,pad_left]
    simp only [pauliMatrix, Fin.val_zero, pow_zero, one_mul,Function.comp_apply]
    rw [← Finset.prod_mul_prod_compl (sites f), Finset.prod_eq_one (s := (sites f)ᶜ)]
    · simp only [sites,Finset.prod_map,place_at, mul_one]
    · intro i hi
      have hoff := Finset.mem_compl.mp hi
      rw [place_off _ _ _ hoff,place_off _ _ _ hoff]
      rcases h i hoff with hp|⟨hp,hc⟩
      · simp [hp,SinglePauli.matrix]
      · rw [hp,hc]
        rfl
  · push Not at hx
    obtain ⟨i,hi,hbad⟩ := hx
    have hn (v) : place f c v ≠ x := by
      intro he
      exact hbad (by rw [← he,place_off _ _ _ hi])
    have h0 : (p i).matrix (x i) (place f c y i) = 0 := by
      rw [place_off _ _ _ hi]
      rcases h i hi with hp|⟨hp,hc⟩
      · exact hp.symm ▸ (show SinglePauli.I.matrix (x i) (c i) = 0 from Matrix.one_apply_ne hbad)
      · have hx1 : x i = 1 := (show ∀ v : Fin 2, v ≠ 0 → v = 1 by decide) _ (hc ▸ hbad)
        rw [hp,hx1,hc]
        rfl
    rw [pauliMatrix,Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero]
    simp [Matrix.mul_apply,pad,hn]

theorem lifted_action (f : Fin m ↪ Fin n) (c : QubitBasis n) (C : QCode m)
    (p : Fin n → SinglePauli) (r : Fin m → SinglePauli) (L : Operator Logical)
    (h : FixesPadding f c p) (hr : p ∘ f = r)
    (ha : pauliMatrix 0 r * C.encoding = C.encoding * L) :
    pauliMatrix 0 p * (padCode f c C).encoding = (padCode f c C).encoding * L := by
  change pauliMatrix _ _ * (pad f c * C.encoding) = pad f c * C.encoding * L
  rw [← Matrix.mul_assoc,pad_intertwines _ _ _ h,hr, Matrix.mul_assoc,ha,Matrix.mul_assoc]

theorem lift_action (f : Fin m ↪ Fin n) (c : QubitBasis n) (C : QCode m)
    (p : Fin m → SinglePauli) (L : Operator Logical)
    (ha : pauliMatrix 0 p * C.encoding = C.encoding * L) :
    pauliMatrix 0 (liftWord f p) * (padCode f c C).encoding = (padCode f c C).encoding * L :=
  lifted_action _ _ _ _ p L (fun _ hi => Or.inl (lift_off _ _ hi)) (funext (lift_at f p)) ha

theorem pad_detects (f : Fin m ↪ Fin n) (c : QubitBasis n) (C : QCode m)
    {d : ℕ} (h : DetectsBelow C d) : DetectsBelow (padCode f c C) d := by
  classical
  intro S hS O hO
  obtain ⟨A,hA⟩ := hO
  let B : Submodule ℂ (Operator (LocalBasis (fun _ : Fin n => 2) S)) :=
    (gaugeOnlyComplexSubmodule (padCode f c C)).comap (localEmbedLinearMap S)
  have hspan : pauliTensorSpan S ≤ B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    change GaugeOnly (padCode f c C) (localEmbed S (tensorPauli p))
    rw [← pauliMatrix_extendLocalPauli_eq_localEmbed S p]
    let P := extendLocalPauli S p
    have hsub : pauliSupport P ⊆ S := by
      apply pauliSupport_subset_of_outside_identity
      intro i hi
      simp [P,extendLocalPauli,hi]
    obtain ⟨M,hM⟩ := h _ (((restrict_weight f P).trans (Finset.card_le_card hsub)).trans_lt hS)
      _ (pauliMatrix_supportedOn_pauliSupport (P ∘ f))
    obtain ⟨z,hz⟩ := pad_pauli f c P
    refine ⟨z • M,?_⟩
    change (pad f c * C.encoding).conjTranspose * pauliMatrix 0 P * (pad f c * C.encoding) = _
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc C.encoding.conjTranspose,
      Matrix.mul_assoc C.encoding.conjTranspose,hz, Matrix.mul_smul, Matrix.smul_mul,hM,
      Matrix.kronecker_smul]
  rw [tensorPauli_span_eq_top] at hspan
  have hh : A ∈ B := hspan (show A ∈ (⊤ : Submodule ℂ _) by trivial)
  change GaugeOnly (padCode f c C) (localEmbed S A) at hh
  simpa only [hA] using hh

theorem pad_actual (f : Fin m ↪ Fin n) (c : QubitBasis n) (C : QCode m)
    {d : ℕ} (h : HasActualDistance C d) : HasActualDistance (padCode f c C) d := by
  obtain ⟨p,hp,hn⟩ := actualDistance_exists_nongauge_unphasedPauli C h
  refine ⟨pad_detects f c C h.1,_,(lift_weight f p).trans hp,_,
    pauliMatrix_supportedOn_pauliSupport (liftWord f p),?_⟩
  rintro ⟨M,hM⟩
  apply hn
  refine ⟨M,?_⟩
  change (pad f c * C.encoding).conjTranspose * pauliMatrix 0 (liftWord f p) *
    (pad f c * C.encoding) = _ at hM
  have hfix : FixesPadding f c (liftWord f p) := fun _ hi => Or.inl (lift_off _ _ hi)
  have hp' : liftWord f p ∘ f = p := funext (lift_at f p)
  rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (C.encoding.conjTranspose * _),
    pad_intertwines _ _ _ hfix,hp',← Matrix.mul_assoc,Matrix.mul_assoc C.encoding.conjTranspose,
    pad_isometry,Matrix.mul_one] at hM
  exact hM

end CriticalDepth.Delayed
