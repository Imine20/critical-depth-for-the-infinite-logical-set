module

public import Depth.DepthBaseCircuits

@[expose] public section

set_option maxHeartbeats 3000000

/- FourQubitExample -/
section Merged_FourQubitExample
/-!
# The concrete four-qubit distance-two subspace

The four columns are the normalized complementary pairs
0000/1111, 0011/1100, 0101/1010, and 0110/1001. All matrix entries
are explicit. Finite index calculations use kernel-reduced `decide` and
ordinary arithmetic tactics, never an external decision oracle.
-/

noncomputable section

namespace CriticalDepth.Manuscript.FourQubit

open Matrix
open scoped BigOperators Kronecker

def word : Fin 4 → QubitBasis 4 :=
  ![![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 0]]

def complement (x : QubitBasis 4) : QubitBasis 4 := fun i => 1 - x i

@[simp] theorem word_eq_word (i j : Fin 4) : word i = word j ↔ i = j := by
  fin_cases i <;> fin_cases j <;> decide

@[simp] theorem complement_word_eq_complement_word (i j : Fin 4) :
    complement (word i) = complement (word j) ↔ i = j := by
  fin_cases i <;> fin_cases j <;> decide

@[simp] theorem word_ne_complement_word (i j : Fin 4) :
    word i ≠ complement (word j) := by
  fin_cases i <;> fin_cases j <;> decide

@[simp] theorem complement_word_ne_word (i j : Fin 4) :
    complement (word i) ≠ word j := by
  fin_cases i <;> fin_cases j <;> decide

def dirac {α : Type*} [DecidableEq α] (a : α) (x : α) : ℂ := if x = a then 1 else 0

@[simp] theorem star_dirac {α : Type*} [DecidableEq α] (a x : α) :
    star (dirac a x) = dirac a x := by
  by_cases h : x = a <;> simp [dirac, h]

@[simp] theorem sum_dirac_mul {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (f : α → ℂ) : (∑ x, dirac a x * f x) = f a := by
  simp [dirac, ite_mul]

@[simp] theorem sum_mul_dirac {α : Type*} [Fintype α] [DecidableEq α]
    (a : α) (f : α → ℂ) : (∑ x, f x * dirac a x) = f a := by
  simp [dirac, mul_ite]

def scale : ℂ := (Real.sqrt (1 / 2 : ℝ) : ℂ)

theorem scale_norm : star scale * scale = (1 / 2 : ℂ) := by
  have hs : (Real.sqrt (1 / 2 : ℝ)) ^ 2 = (1 / 2 : ℝ) :=
    Real.sq_sqrt (by norm_num)
  change star (Real.sqrt (1 / 2 : ℝ) : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ) = _
  have hstar : star (Real.sqrt (1 / 2 : ℝ) : ℂ) = (Real.sqrt (1 / 2 : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  rw [hstar]
  have hreal : Real.sqrt (1 / 2 : ℝ) * Real.sqrt (1 / 2 : ℝ) = (1 / 2 : ℝ) := by
    simpa only [pow_two] using hs
  simpa using congrArg Complex.ofReal hreal

def encoding : Matrix (QubitBasis 4) (Fin 4 × Fin 1) ℂ :=
  fun x j => scale * (dirac (word j.1) x + dirac (complement (word j.1)) x)

theorem encoding_adjoint_mul_entry (O : Operator (QubitBasis 4))
    (j : Fin 4 × Fin 1) (y : QubitBasis 4) :
    (encoding.conjTranspose * O) j y =
      star scale * (O (word j.1) y + O (complement (word j.1)) y) := by
  classical
  change (∑ x, star (scale * (dirac (word j.1) x +
    dirac (complement (word j.1)) x)) * O x y) = _
  calc
    _ = star scale * (∑ x, dirac (word j.1) x * O x y) +
        star scale * (∑ x, dirac (complement (word j.1)) x * O x y) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      rw [star_mul, star_add, star_dirac, star_dirac]
      ring
    _ = _ := by rw [sum_dirac_mul, sum_dirac_mul, mul_add]

theorem encoding_compression_entry (O : Operator (QubitBasis 4))
    (j k : Fin 4 × Fin 1) :
    (encoding.conjTranspose * O * encoding) j k =
      (star scale * scale) *
        (O (word j.1) (word k.1) + O (word j.1) (complement (word k.1)) +
          O (complement (word j.1)) (word k.1) +
          O (complement (word j.1)) (complement (word k.1))) := by
  classical
  change (∑ x, (encoding.conjTranspose * O) j x * encoding x k) = _
  simp only [encoding_adjoint_mul_entry, encoding]
  calc
    _ = (star scale * scale) *
        ((∑ x, O (word j.1) x * dirac (word k.1) x) +
          (∑ x, O (word j.1) x * dirac (complement (word k.1)) x) +
          (∑ x, O (complement (word j.1)) x * dirac (word k.1) x) +
          (∑ x, O (complement (word j.1)) x * dirac (complement (word k.1)) x)) := by
      conv_rhs => simp only [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = _ := by simp only [sum_mul_dirac]

theorem encoding_isometry : encoding.conjTranspose * encoding = 1 := by
  have hc := encoding_compression_entry (1 : Operator (QubitBasis 4))
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a
  fin_cases b
  change (encoding.conjTranspose * encoding) (i, 0) (j, 0) =
    (1 : Operator (Fin 4 × Fin 1)) (i, 0) (j, 0)
  have hh := hc (i, 0) (j, 0)
  simp only [Matrix.mul_one] at hh
  rw [hh, scale_norm]
  by_cases hij : i = j
  · subst j
    norm_num [Matrix.one_apply]
  · simp [Matrix.one_apply, hij]

def code : Code 4 (fun _ => 2) (2 ^ 2) 1 where
  encoding := encoding
  isometry := encoding_isometry

def sitePauli (site : Fin 4) (p : SinglePauli) : Fin 4 → SinglePauli :=
  fun i => if i = site then p else .I

def weightTwoPauli : Fin 4 → SinglePauli := fun i => if i = 0 ∨ i = 1 then .Z else .I

def logicalZ : Operator (Fin 4) :=
  fun i j => if i = j then if i.val < 2 then 1 else -1 else 0

theorem sitePauli_compression (site : Fin 4) (p : SinglePauli) :
    encoding.conjTranspose * pauliMatrix 0 (sitePauli site p) * encoding =
      if p = .I then 1 else 0 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a
  fin_cases b
  rw [encoding_compression_entry, scale_norm]
  fin_cases site <;> cases p <;> fin_cases i <;> fin_cases j <;>
    norm_num [sitePauli, pauliMatrix, word, complement, SinglePauli.matrix,
      Fin.prod_univ_succ, Matrix.one_apply]

theorem weightTwoPauli_compression :
    encoding.conjTranspose * pauliMatrix 0 weightTwoPauli * encoding =
      logicalZ ⊗ₖ (1 : Operator (Fin 1)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases a
  fin_cases b
  rw [encoding_compression_entry, scale_norm]
  fin_cases i <;> fin_cases j <;>
    norm_num [weightTwoPauli, pauliMatrix, word, complement, SinglePauli.matrix,
      logicalZ, Matrix.kronecker_apply, Fin.prod_univ_succ]

theorem weightTwoPauli_supported :
    SupportedOn (pauliMatrix 0 weightTwoPauli) ({0, 1} : Finset (Fin 4)) := by
  apply pauliMatrix_supportedOn_of_outside_identity
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
  simp [weightTwoPauli, hi.1, hi.2]

theorem weightTwoPauli_nongauge : ¬ GaugeOnly code (pauliMatrix 0 weightTwoPauli) := by
  rintro ⟨M, hM⟩
  change encoding.conjTranspose * pauliMatrix 0 weightTwoPauli * encoding = _ at hM
  rw [weightTwoPauli_compression] at hM
  have h0 := congrArg (fun A : Operator (Fin 4 × Fin 1) => A (0, 0) (0, 0)) hM
  have h2 := congrArg (fun A : Operator (Fin 4 × Fin 1) => A (2, 0) (2, 0)) hM
  have hp : (1 : ℂ) = M 0 0 := by simpa [logicalZ, Matrix.kronecker_apply] using h0
  have hn : (-1 : ℂ) = M 0 0 := by simpa [logicalZ, Matrix.kronecker_apply] using h2
  have hh : (1 : ℂ) = -1 := hp.trans hn.symm
  norm_num at hh

/-- An actual supported, undetectable weight-two operator for this encoding. -/
theorem explicit_distance_witness :
    ∃ S : Finset (Fin 4), S.card = 2 ∧ ∃ O : Operator (QubitBasis 4),
      SupportedOn O S ∧ ¬ GaugeOnly code O := by
  exact ⟨{0, 1}, by decide, pauliMatrix 0 weightTwoPauli,
    weightTwoPauli_supported, weightTwoPauli_nongauge⟩

theorem sitePauli_gaugeOnly (site : Fin 4) (p : SinglePauli) :
    GaugeOnly code (pauliMatrix 0 (sitePauli site p)) := by
  refine ⟨if p = .I then 1 else 0, ?_⟩
  change encoding.conjTranspose * pauliMatrix 0 (sitePauli site p) * encoding = _
  rw [sitePauli_compression]
  by_cases hp : p = .I
  · simp [hp, Matrix.one_kronecker_one]
  · simp [hp]

theorem allIdentity_pauliMatrix : pauliMatrix (0 : Fin 4) (fun _ : Fin 4 => SinglePauli.I) = 1 := by
  rw [pauliMatrix_zero_eq_tensorEntries]
  exact tensorEntries_one

theorem detectsBelow_two : DetectsBelow code 2 := by
  classical
  intro S hS O hO
  obtain ⟨A, hA⟩ := hO
  let B : Submodule ℂ (Operator (LocalBasis (fun _ : Fin 4 => 2) S)) :=
    (gaugeOnlyComplexSubmodule code).comap (localEmbedLinearMap S)
  have hPauli : ∀ p : S → SinglePauli,
      GaugeOnly code (pauliMatrix 0 (extendLocalPauli S p)) := by
    intro p
    by_cases hempty : S = ∅
    · have hp : extendLocalPauli S p = fun _ => SinglePauli.I := by
        funext i
        simp [extendLocalPauli, hempty]
      rw [hp, allIdentity_pauliMatrix]
      refine ⟨1, ?_⟩
      simp [code, encoding_isometry, Matrix.one_kronecker_one]
    · have hcard : S.card = 1 := by
        have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
        omega
      obtain ⟨site, hsite⟩ := Finset.card_eq_one.mp hcard
      have hsite_mem : site ∈ S := by rw [hsite]; simp
      let psite : SinglePauli := p ⟨site, hsite_mem⟩
      have hp : extendLocalPauli S p = sitePauli site psite := by
        funext i
        by_cases hi : i = site
        · subst i
          simp [extendLocalPauli, sitePauli, psite, hsite_mem]
        · have hiS : i ∉ S := by rw [hsite]; simpa using hi
          simp [extendLocalPauli, sitePauli, hi, hiS]
      rw [hp]
      exact sitePauli_gaugeOnly site psite
  have hspan : pauliTensorSpan S ≤ B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    change GaugeOnly code (localEmbed S (tensorPauli p))
    rw [← pauliMatrix_extendLocalPauli_eq_localEmbed S p]
    exact hPauli p
  rw [tensorPauli_span_eq_top] at hspan
  have hAB : A ∈ B := hspan (show A ∈ (⊤ : Submodule ℂ _) by trivial)
  change GaugeOnly code (localEmbed S A) at hAB
  simpa only [hA] using hAB

theorem hasActualDistance_two : HasActualDistance code 2 :=
  ⟨detectsBelow_two, explicit_distance_witness⟩

end CriticalDepth.Manuscript.FourQubit
end -- explicit closure of the original file-level noncomputable section
end Merged_FourQubitExample

/- PauliCompression -/
section Merged_PauliCompression
/-!
# Parallel q-site Pauli compression

The buckets below are actual finite subsets of the original physical sites.
Their construction enumerates the active support, groups consecutive positions
by division by q, and retains the first physical site in each nonempty bucket.
-/

noncomputable section

namespace CriticalDepth.Manuscript

open Matrix
open scoped BigOperators

variable {n : ℕ}

def rankBucket (S : Finset (Fin n)) (e : Fin S.card ≃ S) (q b : ℕ) :
    Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin S.card => i.val / q = b).image fun i => (e i).val

theorem rankBucket_subset (S : Finset (Fin n)) (e : Fin S.card ≃ S) (q b : ℕ) :
    rankBucket S e q b ⊆ S := by
  intro x hx
  obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hx
  exact (e i).property

theorem rankBucket_disjoint (S : Finset (Fin n)) (e : Fin S.card ≃ S)
    (q b c : ℕ) (hbc : b ≠ c) : Disjoint (rankBucket S e q b) (rankBucket S e q c) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hy
  have hij : i = j := e.injective (Subtype.ext (hix.trans hjx.symm))
  have hib : i.val / q = b := (Finset.mem_filter.mp hi).2
  have hjc : j.val / q = c := (Finset.mem_filter.mp hj).2
  apply hbc
  exact hib.symm.trans ((congrArg (fun k : Fin S.card => k.val / q) hij).trans hjc)

theorem rankBucket_card_le (S : Finset (Fin n)) (e : Fin S.card ≃ S)
    (q b : ℕ) (hq : 0 < q) : (rankBucket S e q b).card ≤ q := by
  classical
  let B : Finset (Fin S.card) := Finset.univ.filter fun i => i.val / q = b
  let remainder : B → Fin q := fun i => ⟨i.val.val % q, Nat.mod_lt _ hq⟩
  have hinj : Function.Injective remainder := by
    intro i j hij
    apply Subtype.ext
    apply Fin.ext
    have hrem : i.val.val % q = j.val.val % q := congrArg Fin.val hij
    have hi : i.val.val / q = b := (Finset.mem_filter.mp i.property).2
    have hj : j.val.val / q = b := (Finset.mem_filter.mp j.property).2
    have hid := Nat.mod_add_div i.val.val q
    have hjd := Nat.mod_add_div j.val.val q
    rw [hi] at hid
    rw [hj] at hjd
    omega
  calc
    (rankBucket S e q b).card ≤ B.card := by apply Finset.card_image_le
    _ ≤ q := by
      have hc := Fintype.card_le_of_injective remainder hinj
      simpa using hc

theorem mul_div_self_of_pos (b q : ℕ) (hq : 0 < q) : b * q / q = b := by
  have hlo : b ≤ b * q / q := by
    by_contra hn
    have hlt : b * q / q < b := by omega
    have hbad : b * q < b * q := (Nat.div_lt_iff_lt_mul hq).mp hlt
    exact (lt_irrefl _ hbad)
  have hhi : b * q / q < b + 1 := by
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    rw [Nat.add_mul, one_mul]
    omega
  omega

theorem bucket_first_lt (w q : ℕ) (hq : 0 < q)
    (b : Fin (Arithmetic.ceilDiv w q)) : b.val * q < w := by
  by_contra hn
  have hle : w ≤ b.val * q := by omega
  have hb : Arithmetic.ceilDiv w q ≤ b.val :=
    (Arithmetic.ceilDiv_le_iff w q b.val hq).mpr hle
  exact (Nat.not_le_of_gt b.isLt) hb

def bucketPivot (S : Finset (Fin n)) (e : Fin S.card ≃ S) (q : ℕ) (hq : 0 < q)
    (b : Fin (Arithmetic.ceilDiv S.card q)) : Fin n :=
  (e ⟨b.val * q, bucket_first_lt S.card q hq b⟩).val

theorem bucketPivot_mem (S : Finset (Fin n)) (e : Fin S.card ≃ S) (q : ℕ) (hq : 0 < q)
    (b : Fin (Arithmetic.ceilDiv S.card q)) :
    bucketPivot S e q hq b ∈ rankBucket S e q b.val := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨⟨b.val * q, bucket_first_lt S.card q hq b⟩, ?_, rfl⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, mul_div_self_of_pos b.val q hq⟩

theorem rankBucket_nonempty (S : Finset (Fin n)) (e : Fin S.card ≃ S) (q : ℕ)
    (hq : 0 < q) (b : Fin (Arithmetic.ceilDiv S.card q)) :
    (rankBucket S e q b.val).Nonempty :=
  ⟨bucketPivot S e q hq b, bucketPivot_mem S e q hq b⟩

theorem rankBucket_cover (S : Finset (Fin n)) (e : Fin S.card ≃ S) (q : ℕ)
    (hq : 0 < q) (x : Fin n) (hx : x ∈ S) :
    ∃ b : Fin (Arithmetic.ceilDiv S.card q), x ∈ rankBucket S e q b.val := by
  classical
  let i : Fin S.card := e.symm ⟨x, hx⟩
  have hw : S.card ≤ Arithmetic.ceilDiv S.card q * q :=
    (Arithmetic.ceilDiv_le_iff S.card q _ hq).mp (le_refl _)
  have hb : i.val / q < Arithmetic.ceilDiv S.card q := by
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    exact i.isLt.trans_le hw
  refine ⟨⟨i.val / q, hb⟩, ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
  simp [i]

theorem bucketPivot_injective (S : Finset (Fin n)) (e : Fin S.card ≃ S)
    (q : ℕ) (hq : 0 < q) : Function.Injective (bucketPivot S e q hq) := by
  classical
  intro b c hbc
  by_contra hne
  have hv : b.val ≠ c.val := fun h => hne (Fin.ext h)
  have hd := rankBucket_disjoint S e q b.val c.val hv
  have hb := bucketPivot_mem S e q hq b
  have hc : bucketPivot S e q hq b ∈ rankBucket S e q c.val := by
    rw [hbc]
    exact bucketPivot_mem S e q hq c
  exact Finset.disjoint_left.mp hd hb hc

theorem ceilDiv_support_le_sites (S : Finset (Fin n)) (q : ℕ) (hq : 1 ≤ q) :
    Arithmetic.ceilDiv S.card q ≤ n := by
  have hqpos : 0 < q := by omega
  have hcount : Arithmetic.ceilDiv S.card q ≤ S.card := by
    apply (Arithmetic.ceilDiv_le_iff S.card q S.card hqpos).mpr
    simpa using Nat.mul_le_mul_left S.card hq
  have hsites : S.card ≤ n := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.subset_univ S)
      _ = n := by simp
  exact hcount.trans hsites

def tensorEntriesMonoidHom (I : Type*) [Fintype I] [DecidableEq I] :
    (I → Operator (Fin 2)) →* Operator (I → Fin 2) where
  toFun := tensorEntries
  map_one' := tensorEntries_one
  map_mul' := tensorEntries_mul

private theorem monoidHom_list_prod {M N : Type*} [Monoid M] [Monoid N]
    (f : M →* N) (xs : List M) : f xs.prod = (xs.map f).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem pi_list_prod_apply {I M : Type*} [Monoid M]
    (xs : List (I → M)) (i : I) : xs.prod i = (xs.map fun f => f i).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem list_prod_eq_one_of_forall {J M : Type*} [Monoid M]
    (indices : List J) (f : J → M) (h : ∀ j ∈ indices, f j = 1) :
    (indices.map f).prod = 1 := by
  revert h
  induction indices with
  | nil => simp
  | cons j indices ih =>
      intro h
      have hj := h j (by simp)
      have hr : ∀ k ∈ indices, f k = 1 := by
        intro k hk
        exact h k (by simp [hk])
      simp [hj, ih hr]

private theorem list_prod_eq_selected {J M : Type*} [Monoid M]
    (indices : List J) (f : J → M) (j : J) (hn : indices.Nodup) (hj : j ∈ indices)
    (hother : ∀ k ∈ indices, k ≠ j → f k = 1) : (indices.map f).prod = f j := by
  classical
  revert hn hj hother
  induction indices with
  | nil => simp
  | cons i indices ih =>
      intro hn hj hother
      have hi : i ∉ indices := (List.nodup_cons.mp hn).1
      have hr : indices.Nodup := (List.nodup_cons.mp hn).2
      by_cases hij : i = j
      · subst i
        have htail : ∀ k ∈ indices, f k = 1 := by
          intro k hk
          apply hother k (by simp [hk])
          intro hkj
          subst k
          exact hi hk
        simp [list_prod_eq_one_of_forall indices f htail]
      · have hjtail : j ∈ indices := by
          rcases List.mem_cons.mp hj with hji | hjtail
          · exact False.elim (hij hji.symm)
          · exact hjtail
        have hfi : f i = 1 := hother i (by simp) hij
        have htail : ∀ k ∈ indices, k ≠ j → f k = 1 := by
          intro k hk hkj
          exact hother k (by simp [hk]) hkj
        simp only [List.map_cons, List.prod_cons, hfi, one_mul]
        exact ih hr hjtail htail

def maskPauli (p : Fin n → SinglePauli) (G : Finset (Fin n)) : Fin n → SinglePauli :=
  fun i => if i ∈ G then p i else .I

theorem maskPauli_supportedOn (p : Fin n → SinglePauli) (G : Finset (Fin n)) :
    SupportedOn (pauliMatrix (0 : Fin 4) (maskPauli p G)) G := by
  classical
  apply pauliMatrix_supportedOn_of_outside_identity
  intro i hi
  simp [maskPauli, hi]

def allSlots (n : ℕ) : List (Fin n) := List.ofFn fun i => i

private theorem allSlots_nodup (n : ℕ) : (allSlots n).Nodup := by
  unfold allSlots
  apply List.nodup_iff_eq_of_getElem_eq.mpr
  intro i j hi hj hij
  have hij' := congrArg Fin.val hij
  simpa only [List.getElem_ofFn] using hij'

private theorem mem_allSlots (j : Fin n) : j ∈ allSlots n := by
  simp [allSlots]

/-- A disjoint cover factors the actual Pauli matrix into its masked block matrices. -/
theorem pauliMatrix_eq_masked_product (p : Fin n → SinglePauli)
    (G : Fin n → Finset (Fin n))
    (hdis : ∀ i j, i ≠ j → Disjoint (G i) (G j))
    (hcover : ∀ x ∈ pauliSupport p, ∃ j, x ∈ G j) :
    pauliMatrix (0 : Fin 4) p =
      (List.ofFn fun j => pauliMatrix (0 : Fin 4) (maskPauli p (G j))).prod := by
  classical
  let F : Fin n → Fin n → Operator (Fin 2) :=
    fun j x => (maskPauli p (G j) x).matrix
  have hfamily : (fun x => (p x).matrix) = ((allSlots n).map F).prod := by
    funext x
    rw [pi_list_prod_apply]
    simp only [List.map_map, Function.comp_def]
    by_cases hpx : p x = .I
    · have hones : ∀ j ∈ allSlots n, F j x = 1 := by
        intro j _hj
        simp [F, maskPauli, hpx, SinglePauli.matrix]
      rw [list_prod_eq_one_of_forall (allSlots n) (fun j => F j x) hones]
      simp [hpx, SinglePauli.matrix]
    · have hx : x ∈ pauliSupport p := by simp [pauliSupport, hpx]
      obtain ⟨j, hxj⟩ := hcover x hx
      have hothers : ∀ k ∈ allSlots n, k ≠ j → F k x = 1 := by
        intro k _hk hkj
        have hxk : x ∉ G k := by
          intro hxk
          exact Finset.disjoint_left.mp (hdis k j hkj) hxk hxj
        simp [F, maskPauli, hxk, SinglePauli.matrix]
      have hs := list_prod_eq_selected (allSlots n) (fun k => F k x) j
        (allSlots_nodup n) (mem_allSlots j) hothers
      calc
        (p x).matrix = F j x := by simp [F, maskPauli, hxj]
        _ = ((allSlots n).map fun k => F k x).prod := hs.symm
  calc
    pauliMatrix (0 : Fin 4) p = tensorEntriesMonoidHom (Fin n) (fun x => (p x).matrix) :=
      pauliMatrix_zero_eq_tensorEntries p
    _ = tensorEntriesMonoidHom (Fin n) (((allSlots n).map F).prod) :=
      congrArg (tensorEntriesMonoidHom (Fin n)) hfamily
    _ = (((allSlots n).map F).map (tensorEntriesMonoidHom (Fin n))).prod :=
      monoidHom_list_prod _ _
    _ = (List.ofFn fun j => pauliMatrix (0 : Fin 4) (maskPauli p (G j))).prod := by
      simp [allSlots, List.map_ofFn, tensorEntriesMonoidHom,
        pauliMatrix_zero_eq_tensorEntries, F, Function.comp_def]

private theorem unitary_list_prod {dim : Fin n → ℕ}
    (gates : List (Operator (PhysicalBasis n dim))) (h : ∀ U ∈ gates, IsUnitary U) :
    IsUnitary gates.prod := by
  revert h
  induction gates with
  | nil =>
      intro h
      constructor <;> simp
  | cons U gates ih =>
      intro h
      apply unitary_mul (h U (by simp))
      apply ih
      intro V hV
      exact h V (by simp [hV])

theorem Layer.eval_isUnitary {q : ℕ} {dim : Fin n → ℕ} (L : Layer n dim q) :
    IsUnitary L.eval := by
  apply unitary_list_prod
  intro U hU
  have hU' : ∃ i, L.gate i = U := by
    simpa only [List.mem_reverse, List.mem_ofFn] using hU
  obtain ⟨i, rfl⟩ := hU'
  exact L.unitary i

def unitaryConjugationHom {α : Type*} [Fintype α] [DecidableEq α]
    (U : Operator α) (hU : IsUnitary U) : Operator α →* Operator α where
  toFun := fun P => U * P * star U
  map_one' := by simpa using hU.2
  map_mul' := by
    intro P Q
    calc
      U * (P * Q) * star U = U * P * (star U * U) * Q * star U := by
        rw [hU.1]
        simp only [mul_assoc, mul_one]
      _ = (U * P * star U) * (U * Q * star U) := by simp only [mul_assoc]

private theorem indexed_layer_conjugation {q : ℕ} {dim : Fin n → ℕ}
    (L : Layer n dim q) (indices : List (Fin n)) (hn : indices.Nodup) (j : Fin n)
    (P Q : Operator (PhysicalBasis n dim))
    (hP : SupportedOn P (L.support j)) (hQ : SupportedOn Q (L.support j))
    (hown : L.gate j * P * star (L.gate j) = Q) :
    (indices.map L.gate).prod * P * star ((indices.map L.gate).prod) =
      if j ∈ indices then Q else P := by
  classical
  revert hn
  induction indices with
  | nil =>
      intro hn
      simp
  | cons i indices ih =>
      intro hn
      have hi : i ∉ indices := (List.nodup_cons.mp hn).1
      have hr : indices.Nodup := (List.nodup_cons.mp hn).2
      have hinter :
          (L.gate i * (indices.map L.gate).prod) * P *
              star (L.gate i * (indices.map L.gate).prod) =
            L.gate i * ((indices.map L.gate).prod * P *
              star ((indices.map L.gate).prod)) * star (L.gate i) := by
        rw [star_mul]
        simp only [mul_assoc]
      simp only [List.map_cons, List.prod_cons]
      rw [hinter, ih hr]
      by_cases hij : i = j
      · subst i
        simpa [hi] using hown
      · have hji : j ≠ i := Ne.symm hij
        have hfixedP : L.gate i * P * star (L.gate i) = P :=
          hP.conjugate_disjoint (L.locality i) (L.disjoint j i hji) (L.unitary i)
        have hfixedQ : L.gate i * Q * star (L.gate i) = Q :=
          hQ.conjugate_disjoint (L.locality i) (L.disjoint j i hji) (L.unitary i)
        by_cases hjtail : j ∈ indices <;>
          simp [hjtail, hij, hji, hfixedP, hfixedQ]

/-- All other gates cancel, so a layer acts on a block by that block's own gate. -/
theorem Layer.eval_conjugate_of_gate {q : ℕ} {dim : Fin n → ℕ}
    (L : Layer n dim q) (j : Fin n) (P Q : Operator (PhysicalBasis n dim))
    (hP : SupportedOn P (L.support j)) (hQ : SupportedOn Q (L.support j))
    (hown : L.gate j * P * star (L.gate j) = Q) :
    L.eval * P * star L.eval = Q := by
  classical
  let indices := (allSlots n).reverse
  have hn : indices.Nodup := by
    simpa only [indices, List.nodup_reverse] using allSlots_nodup n
  have hj : j ∈ indices := by simp [indices, allSlots]
  have hg : indices.map L.gate = (List.ofFn L.gate).reverse := by
    simp [indices, allSlots, List.map_reverse, List.map_ofFn, Function.comp_def]
  have hh := indexed_layer_conjugation L indices hn j P Q hP hQ hown
  rw [hg] at hh
  simpa only [Layer.eval, hj, if_true] using hh

/-- Parallel block identities assemble to a conjugation of the full Pauli string. -/
theorem Layer.conjugate_pauli_of_masked_blocks {q : ℕ}
    (L : Layer n (fun _ => 2) q) (p p' : Fin n → SinglePauli)
    (hcover : ∀ x ∈ pauliSupport p, ∃ j, x ∈ L.support j)
    (hcover' : ∀ x ∈ pauliSupport p', ∃ j, x ∈ L.support j)
    (hblock : ∀ j,
      L.gate j * pauliMatrix (0 : Fin 4) (maskPauli p (L.support j)) * star (L.gate j) =
        pauliMatrix (0 : Fin 4) (maskPauli p' (L.support j))) :
    L.eval * pauliMatrix (0 : Fin 4) p * star L.eval = pauliMatrix (0 : Fin 4) p' := by
  classical
  let f := unitaryConjugationHom L.eval L.eval_isUnitary
  have hlocal : ∀ j,
      f (pauliMatrix (0 : Fin 4) (maskPauli p (L.support j))) =
        pauliMatrix (0 : Fin 4) (maskPauli p' (L.support j)) := by
    intro j
    exact L.eval_conjugate_of_gate j _ _
      (maskPauli_supportedOn p (L.support j)) (maskPauli_supportedOn p' (L.support j))
      (hblock j)
  change f (pauliMatrix (0 : Fin 4) p) = pauliMatrix (0 : Fin 4) p'
  rw [pauliMatrix_eq_masked_product p L.support L.disjoint hcover,
    monoidHom_list_prod]
  have hlist :
      (List.ofFn fun j => pauliMatrix (0 : Fin 4) (maskPauli p (L.support j))).map f =
        List.ofFn fun j => pauliMatrix (0 : Fin 4) (maskPauli p' (L.support j)) := by
    simp [List.map_ofFn, Function.comp_def, hlocal]
  rw [hlist]
  exact (pauliMatrix_eq_masked_product p' L.support L.disjoint hcover').symm

def paddedBucket (S : Finset (Fin n)) (e : Fin S.card ≃ S) (q : ℕ)
    (i : Fin n) : Finset (Fin n) :=
  if i.val < Arithmetic.ceilDiv S.card q then rankBucket S e q i.val else ∅

theorem paddedBucket_disjoint (S : Finset (Fin n)) (e : Fin S.card ≃ S) (q : ℕ)
    (i j : Fin n) (hij : i ≠ j) : Disjoint (paddedBucket S e q i) (paddedBucket S e q j) := by
  classical
  by_cases hi : i.val < Arithmetic.ceilDiv S.card q <;>
    by_cases hj : j.val < Arithmetic.ceilDiv S.card q
  · simp only [paddedBucket, hi, hj, if_true]
    exact rankBucket_disjoint S e q i.val j.val (fun h => hij (Fin.ext h))
  · simp [paddedBucket, hi, hj]
  · simp [paddedBucket, hi, hj]
  · simp [paddedBucket, hi, hj]

theorem paddedBucket_card_le (S : Finset (Fin n)) (e : Fin S.card ≃ S)
    (q : ℕ) (hq : 0 < q) (i : Fin n) : (paddedBucket S e q i).card ≤ q := by
  classical
  by_cases hi : i.val < Arithmetic.ceilDiv S.card q
  · simpa only [paddedBucket, hi, if_true] using rankBucket_card_le S e q i.val hq
  · simp [paddedBucket, hi]

theorem paddedBucket_cover (S : Finset (Fin n)) (e : Fin S.card ≃ S)
    (q : ℕ) (hq : 1 ≤ q) (x : Fin n) (hx : x ∈ S) :
    ∃ i : Fin n, x ∈ paddedBucket S e q i := by
  classical
  obtain ⟨b, hb⟩ := rankBucket_cover S e q (by omega) x hx
  let i : Fin n := ⟨b.val, b.isLt.trans_le (ceilDiv_support_le_sites S q hq)⟩
  refine ⟨i, ?_⟩
  simpa only [paddedBucket, i, b.isLt, if_true] using hb

def bucketPivotSet (S : Finset (Fin n)) (e : Fin S.card ≃ S) (q : ℕ) (hq : 0 < q) :
    Finset (Fin n) := Finset.univ.image (bucketPivot S e q hq)

def bucketTarget (S : Finset (Fin n)) (e : Fin S.card ≃ S) (q : ℕ) (hq : 0 < q) :
    Fin n → SinglePauli := fun x => if x ∈ bucketPivotSet S e q hq then .Z else .I

theorem bucketTarget_support (S : Finset (Fin n)) (e : Fin S.card ≃ S)
    (q : ℕ) (hq : 0 < q) : pauliSupport (bucketTarget S e q hq) = bucketPivotSet S e q hq := by
  classical
  ext x
  simp [pauliSupport, bucketTarget]

theorem bucketTarget_support_card (S : Finset (Fin n)) (e : Fin S.card ≃ S)
    (q : ℕ) (hq : 0 < q) :
    (pauliSupport (bucketTarget S e q hq)).card = Arithmetic.ceilDiv S.card q := by
  classical
  rw [bucketTarget_support]
  have hc : (Finset.univ.image (bucketPivot S e q hq)).card =
      (Finset.univ : Finset (Fin (Arithmetic.ceilDiv S.card q))).card := by
    apply Finset.card_image_iff.mpr
    intro b _hb c _hc hbc
    exact bucketPivot_injective S e q hq hbc
  simpa only [bucketPivotSet, Finset.card_univ, Fintype.card_fin] using hc

theorem bucketTarget_support_subset (S : Finset (Fin n)) (e : Fin S.card ≃ S)
    (q : ℕ) (hq : 0 < q) : pauliSupport (bucketTarget S e q hq) ⊆ S := by
  classical
  rw [bucketTarget_support]
  intro x hx
  obtain ⟨b, _hb, rfl⟩ := Finset.mem_image.mp hx
  exact rankBucket_subset S e q b.val (bucketPivot_mem S e q hq b)

theorem mask_bucketTarget_eq_single (S : Finset (Fin n)) (e : Fin S.card ≃ S)
    (q : ℕ) (hq : 0 < q) (b : Fin (Arithmetic.ceilDiv S.card q)) :
    maskPauli (bucketTarget S e q hq) (rankBucket S e q b.val) =
      singleSitePauli (bucketPivot S e q hq b) .Z := by
  classical
  funext x
  by_cases hxp : x = bucketPivot S e q hq b
  · subst x
    have hpivot : bucketPivot S e q hq b ∈ bucketPivotSet S e q hq :=
      Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
    simp [maskPauli, bucketTarget, singleSitePauli, hpivot, bucketPivot_mem]
  · by_cases hxb : x ∈ rankBucket S e q b.val
    · have hn : x ∉ bucketPivotSet S e q hq := by
        intro hx
        obtain ⟨c, _hc, hcx⟩ := Finset.mem_image.mp hx
        by_cases hcb : c = b
        · subst c
          exact hxp hcx.symm
        · have hv : c.val ≠ b.val := fun h => hcb (Fin.ext h)
          have hmem : bucketPivot S e q hq c ∈ rankBucket S e q b.val := by
            rw [hcx]
            exact hxb
          exact Finset.disjoint_left.mp (rankBucket_disjoint S e q c.val b.val hv)
            (bucketPivot_mem S e q hq c) hmem
      simp [maskPauli, bucketTarget, singleSitePauli, hxb, hn, hxp]
    · simp [maskPauli, singleSitePauli, hxb, hxp]

theorem maskPauli_empty (p : Fin n → SinglePauli) : maskPauli p ∅ = fun _ => .I := by
  funext i
  simp [maskPauli]

/-- One actual parallel q-ary layer performs exactly one ceiling-division round. -/
theorem pauli_compression_layer (q : ℕ) (hq : 1 ≤ q) (p : Fin n → SinglePauli) :
    ∃ p' : Fin n → SinglePauli, ∃ L : Layer n (fun _ => 2) q,
      L.eval * pauliMatrix (0 : Fin 4) p * star L.eval = pauliMatrix (0 : Fin 4) p' ∧
        (pauliSupport p').card = Arithmetic.ceilDiv (pauliSupport p).card q := by
  classical
  let S := pauliSupport p
  let e : Fin S.card ≃ S := S.equivFin.symm
  have hqpos : 0 < q := by omega
  let G : Fin n → Finset (Fin n) := paddedBucket S e q
  let p' := bucketTarget S e q hqpos
  have hgate : ∀ i : Fin n, ∃ U : Operator (QubitBasis n), IsUnitary U ∧ SupportedOn U (G i) ∧
      U * pauliMatrix (0 : Fin 4) (maskPauli p (G i)) * star U =
        pauliMatrix (0 : Fin 4) (maskPauli p' (G i)) := by
    intro i
    by_cases hi : i.val < Arithmetic.ceilDiv S.card q
    · let b : Fin (Arithmetic.ceilDiv S.card q) := ⟨i.val, hi⟩
      let j := bucketPivot S e q hqpos b
      have hG : G i = rankBucket S e q b.val := by simp [G, paddedBucket, hi, b]
      have hj : j ∈ G i := by rw [hG]; exact bucketPivot_mem S e q hqpos b
      have hjS : j ∈ S := rankBucket_subset S e q b.val (by simpa only [hG] using hj)
      have hpj : p j ≠ .I := (Finset.mem_filter.mp hjS).2
      have hmaskj : maskPauli p (G i) j ≠ .I := by simpa [maskPauli, hj] using hpj
      have hout : ∀ x, x ∉ G i → maskPauli p (G i) x = .I := by
        intro x hx
        simp [maskPauli, hx]
      obtain ⟨U, hU, hsupp, hconj⟩ :=
        pauli_group_to_single_site (G i) (maskPauli p (G i)) hout j hj hmaskj
      refine ⟨U, hU, hsupp, ?_⟩
      have htarget : maskPauli p' (G i) = singleSitePauli j .Z := by
        rw [hG]
        exact mask_bucketTarget_eq_single S e q hqpos b
      rw [htarget]
      exact hconj
    · have hG : G i = ∅ := by simp [G, paddedBucket, hi]
      refine ⟨1, ⟨by simp, by simp⟩, supportedOn_one (G i), ?_⟩
      simp only [hG, maskPauli_empty, one_mul, star_one, mul_one]
  choose gate hunit hsupp hconj using hgate
  let L : Layer n (fun _ => 2) q :=
    { support := G
      gate := gate
      disjoint := paddedBucket_disjoint S e q
      arity := paddedBucket_card_le S e q hqpos
      locality := hsupp
      unitary := hunit }
  refine ⟨p', L, ?_, ?_⟩
  · apply L.conjugate_pauli_of_masked_blocks p p'
    · intro x hx
      exact paddedBucket_cover S e q hq x hx
    · intro x hx
      exact paddedBucket_cover S e q hq x (bucketTarget_support_subset S e q hqpos hx)
    · exact hconj
  · exact bucketTarget_support_card S e q hqpos

end CriticalDepth.Manuscript
end -- explicit closure of the original file-level noncomputable section
end Merged_PauliCompression

/- CircuitPoints -/
section Merged_CircuitPoints
/-!
# Actual complex circuits give points of the coordinate algebra

Local witnesses come from the supplied layer locality proofs. Their adjoints
provide inverse coordinates; no unembedded local inverse equation is needed.
The two encoded relations follow from the original encoded unitary action.
-/

noncomputable section

namespace CriticalDepth.Manuscript

open Matrix
open scoped BigOperators Kronecker

variable {n ℓ g h q : ℕ} {dim : Fin n → ℕ}

def pointLocalGate (L : Fin h → Layer n dim q) (p : GateIndex n h) :
    Operator (LocalBasis dim (layoutSupport L p)) :=
  Classical.choose ((L p.1).locality p.2)

theorem pointLocalGate_embed (L : Fin h → Layer n dim q) (p : GateIndex n h) :
    localEmbed (layoutSupport L p) (pointLocalGate L p) = (L p.1).gate p.2 :=
  (Classical.choose_spec ((L p.1).locality p.2)).symm

def actualCircuitAssignment (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) :
    CircuitVariable dim ℓ g h (layoutSupport L) → ℂ
  | .inl ⟨p, false, a, b⟩ => pointLocalGate L p a b
  | .inl ⟨p, true, a, b⟩ => (pointLocalGate L p).conjTranspose a b
  | .inr (.inl (false, a, b)) => W a b
  | .inr (.inl (true, a, b)) => W.conjTranspose a b
  | .inr (.inr (false, a, b)) => Z a b
  | .inr (.inr (true, a, b)) => Z.conjTranspose a b

def actualPolynomialPoint (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) :
    CircuitPolynomial (dim := dim) (K := ℓ) (g := g) (layoutSupport L) →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval (actualCircuitAssignment L W Z)

theorem point_localPolynomial_forward (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) (p : GateIndex n h) :
    (localGatePolynomial (layoutSupport L) p false).map (actualPolynomialPoint L W Z) =
      pointLocalGate L p := by
  ext a b
  simp [localGatePolynomial, actualPolynomialPoint, actualCircuitAssignment]

theorem point_localPolynomial_inverse (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) (p : GateIndex n h) :
    (localGatePolynomial (layoutSupport L) p true).map (actualPolynomialPoint L W Z) =
      (pointLocalGate L p).conjTranspose := by
  ext a b
  simp [localGatePolynomial, actualPolynomialPoint, actualCircuitAssignment]

theorem point_physicalPolynomial_forward (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) (p : GateIndex n h) :
    (physicalGatePolynomial (layoutSupport L) p false).map (actualPolynomialPoint L W Z) =
      (L p.1).gate p.2 := by
  rw [physicalGatePolynomial, coefficientEmbed_naturality,
    point_localPolynomial_forward, coefficientEmbed_complex, pointLocalGate_embed]

theorem point_physicalPolynomial_inverse (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) (p : GateIndex n h) :
    (physicalGatePolynomial (layoutSupport L) p true).map (actualPolynomialPoint L W Z) =
      ((L p.1).gate p.2).conjTranspose := by
  rw [physicalGatePolynomial, coefficientEmbed_naturality,
    point_localPolynomial_inverse, coefficientEmbed_complex,
    localEmbed_conjTranspose, pointLocalGate_embed]

theorem point_logicalPolynomial_forward (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) :
    (logicalPolynomial (layoutSupport L) false).map (actualPolynomialPoint L W Z) = W := by
  ext a b
  simp [logicalPolynomial, actualPolynomialPoint, actualCircuitAssignment]

theorem point_logicalPolynomial_inverse (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) :
    (logicalPolynomial (layoutSupport L) true).map (actualPolynomialPoint L W Z) =
      W.conjTranspose := by
  ext a b
  simp [logicalPolynomial, actualPolynomialPoint, actualCircuitAssignment]

theorem point_gaugePolynomial_forward (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) :
    (gaugePolynomial (layoutSupport L) false).map (actualPolynomialPoint L W Z) = Z := by
  ext a b
  simp [gaugePolynomial, actualPolynomialPoint, actualCircuitAssignment]

theorem point_gaugePolynomial_inverse (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) :
    (gaugePolynomial (layoutSupport L) true).map (actualPolynomialPoint L W Z) =
      Z.conjTranspose := by
  ext a b
  simp [gaugePolynomial, actualPolynomialPoint, actualCircuitAssignment]

private theorem point_map_executionGateIndices {α : Type*} (f : GateIndex n h → α) :
    (executionGateIndices (n := n) (h := h)).map f =
      (List.ofFn fun layer : Fin h => List.ofFn fun slot : Fin n => f (layer, slot)).flatten := by
  simp [executionGateIndices, List.map_flatten, List.map_ofFn, Function.comp_def]

private theorem point_reverse_prod_flatten {M : Type*} [Monoid M] (lists : List (List M)) :
    lists.flatten.reverse.prod = (lists.map fun xs => xs.reverse.prod).reverse.prod := by
  induction lists with
  | nil => simp
  | cons xs lists ih => simp [List.reverse_append, List.prod_append, ih]

theorem point_circuitEval_execution (L : Fin h → Layer n dim q) :
    circuitEval L = ((executionGateIndices (n := n) (h := h)).map
      (fun p => (L p.1).gate p.2)).reverse.prod := by
  rw [point_map_executionGateIndices, point_reverse_prod_flatten]
  simp only [circuitEval, Layer.eval, List.map_ofFn, Function.comp_def]

theorem point_totalPolynomial (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) :
    (totalPolynomial (layoutSupport L)).map (actualPolynomialPoint L W Z) = circuitEval L := by
  unfold totalPolynomial
  rw [solutionMap_list_prod]
  simp only [List.map_reverse, List.map_map, Function.comp_def,
    point_physicalPolynomial_forward]
  exact (point_circuitEval_execution L).symm

private theorem point_conjTranspose_list_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (matrices : List (Operator ι)) :
    matrices.prod.conjTranspose = (matrices.reverse.map Matrix.conjTranspose).prod := by
  induction matrices with
  | nil => simp
  | cons A matrices ih =>
      simp [Matrix.conjTranspose_mul, ih, List.reverse_cons, List.map_append, List.prod_append]

theorem point_inverseTotalPolynomial (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) :
    (inverseTotalPolynomial (layoutSupport L)).map (actualPolynomialPoint L W Z) =
      (circuitEval L).conjTranspose := by
  unfold inverseTotalPolynomial
  rw [solutionMap_list_prod, point_circuitEval_execution, point_conjTranspose_list_prod]
  simp only [List.reverse_reverse, List.map_map, Function.comp_def,
    point_physicalPolynomial_inverse]

private theorem point_isUnitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Operator ι) (hA : IsUnitary A) (hB : IsUnitary B) : IsUnitary (A * B) := by
  constructor
  · calc
      star (A * B) * (A * B) = star B * (star A * A) * B := by
        simp only [star_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hA.1, mul_one, hB.1]
  · calc
      (A * B) * star (A * B) = A * (B * star B) * star A := by
        simp only [star_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hB.2, mul_one, hA.2]

private theorem point_isUnitary_list_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (matrices : List (Operator ι)) (hunit : ∀ A ∈ matrices, IsUnitary A) :
    IsUnitary matrices.prod := by
  revert hunit
  induction matrices with
  | nil => intro hunit; constructor <;> simp
  | cons A matrices ih =>
      intro hunit
      exact point_isUnitary_mul A matrices.prod (hunit A (by simp))
        (ih (fun B hB => hunit B (by simp [hB])))

theorem point_circuitEval_isUnitary (L : Fin h → Layer n dim q) : IsUnitary (circuitEval L) := by
  rw [point_circuitEval_execution]
  apply point_isUnitary_list_prod
  intro U hU
  obtain ⟨p, _hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hU)
  exact (L p.1).unitary p.2

private theorem point_star_kronecker {ι κ : Type*}
    (W : Operator ι) (Z : Operator κ) : star (W ⊗ₖ Z) = star W ⊗ₖ star Z := by
  ext ⟨i, a⟩ ⟨j, b⟩
  change star (W j i * Z b a) = star (W j i) * star (Z b a)
  rw [star_mul]
  ring

theorem point_kronecker_isUnitary {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (W : Operator ι) (Z : Operator κ) (hW : IsUnitary W) (hZ : IsUnitary Z) :
    IsUnitary (W ⊗ₖ Z) := by
  constructor
  · rw [point_star_kronecker, ← Matrix.mul_kronecker_mul, hW.1, hZ.1,
      Matrix.one_kronecker_one]
  · rw [point_star_kronecker, ← Matrix.mul_kronecker_mul, hW.2, hZ.2,
      Matrix.one_kronecker_one]

theorem point_encoded_dual (C : Code n dim ℓ g) (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) (hW : IsUnitary W) (hZ : IsUnitary Z)
    (hencoded : circuitEval L * C.encoding = C.encoding * (W ⊗ₖ Z)) :
    C.encoding.conjTranspose * circuitEval L = (W ⊗ₖ Z) * C.encoding.conjTranspose := by
  let U := circuitEval L
  let T := W ⊗ₖ Z
  have hU : IsUnitary U := point_circuitEval_isUnitary L
  have hT : IsUnitary T := point_kronecker_isUnitary W Z hW hZ
  have hadj : C.encoding.conjTranspose * star U = star T * C.encoding.conjTranspose := by
    change C.encoding.conjTranspose * (circuitEval L).conjTranspose =
      (W ⊗ₖ Z).conjTranspose * C.encoding.conjTranspose
    have heq := congrArg Matrix.conjTranspose hencoded
    simpa only [Matrix.conjTranspose_mul] using heq
  change C.encoding.conjTranspose * U = T * C.encoding.conjTranspose
  calc
    C.encoding.conjTranspose * U =
        ((T * star T) * C.encoding.conjTranspose) * U := by rw [hT.2]; simp
    _ = T * (star T * C.encoding.conjTranspose) * U := by
      simp only [Matrix.mul_assoc]
    _ = T * (C.encoding.conjTranspose * star U) * U := by rw [← hadj]
    _ = T * C.encoding.conjTranspose := by
      simp only [Matrix.mul_assoc, hU.1, Matrix.mul_one]

private theorem point_constantPolynomial (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g))
    {ι κ : Type*} (A : Matrix ι κ ℂ) :
    (A.map MvPolynomial.C).map (actualPolynomialPoint L W Z) = A := by
  ext i j
  simpa using (actualPolynomialPoint L W Z).commutes (A i j)

private theorem point_matrixRelation_vanish (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) {ι κ : Type*}
    (A B : Matrix ι κ (CircuitPolynomial (K := ℓ) (g := g) (layoutSupport L)))
    (heq : A.map (actualPolynomialPoint L W Z) = B.map (actualPolynomialPoint L W Z)) :
    ∀ f ∈ matrixRelationEntries (layoutSupport L) A B, actualPolynomialPoint L W Z f = 0 := by
  rintro f ⟨⟨i, j⟩, rfl⟩
  rw [map_sub]
  exact sub_eq_zero.mpr (congrArg (fun M => M i j) heq)

private theorem point_inverseRelation_vanish (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι (CircuitPolynomial (K := ℓ) (g := g) (layoutSupport L)))
    (hinv : A.map (actualPolynomialPoint L W Z) * B.map (actualPolynomialPoint L W Z) = 1 ∧
      B.map (actualPolynomialPoint L W Z) * A.map (actualPolynomialPoint L W Z) = 1) :
    ∀ f ∈ inverseRelationEntries (layoutSupport L) A B,
      actualPolynomialPoint L W Z f = 0 := by
  intro f hf
  rcases hf with hf | hf
  · apply point_matrixRelation_vanish L W Z (A * B) 1 ?_ f hf
    simpa only [solutionMap_mul, solutionMap_one] using hinv.1
  · apply point_matrixRelation_vanish L W Z (B * A) 1 ?_ f hf
    simpa only [solutionMap_mul, solutionMap_one] using hinv.2

/-- Every generator of the defining ideal vanishes at the actual circuit
assignment. The dual relation is derived from the original unitary action. -/
theorem actualPolynomialPoint_relations
    (C : Code n dim ℓ g) (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) (hW : IsUnitary W) (hZ : IsUnitary Z)
    (hencoded : circuitEval L * C.encoding = C.encoding * (W ⊗ₖ Z)) :
    ∀ f ∈ circuitRelations (layoutSupport L) C, actualPolynomialPoint L W Z f = 0 := by
  intro f hf
  simp only [circuitRelations, Set.mem_union, Set.mem_iUnion] at hf
  rcases hf with (((hphysical | hlogical) | hgauge) | hencoding) | hdual
  · obtain ⟨p, hp⟩ := hphysical
    apply point_inverseRelation_vanish L W Z _ _ ?_ f hp
    rw [point_physicalPolynomial_forward, point_physicalPolynomial_inverse]
    exact ⟨((L p.1).unitary p.2).2, ((L p.1).unitary p.2).1⟩
  · apply point_inverseRelation_vanish L W Z _ _ ?_ f hlogical
    rw [point_logicalPolynomial_forward, point_logicalPolynomial_inverse]
    exact ⟨hW.2, hW.1⟩
  · apply point_inverseRelation_vanish L W Z _ _ ?_ f hgauge
    rw [point_gaugePolynomial_forward, point_gaugePolynomial_inverse]
    exact ⟨hZ.2, hZ.1⟩
  · apply point_matrixRelation_vanish L W Z _ _ ?_ f hencoding
    simpa only [solutionMap_mul, point_constantPolynomial, point_totalPolynomial,
      solutionMap_kronecker, point_logicalPolynomial_forward,
      point_gaugePolynomial_forward] using hencoded
  · apply point_matrixRelation_vanish L W Z _ _ ?_ f hdual
    simpa only [solutionMap_mul, point_constantPolynomial, point_totalPolynomial,
      solutionMap_kronecker, point_logicalPolynomial_forward,
      point_gaugePolynomial_forward] using point_encoded_dual C L W Z hW hZ hencoded

theorem actualPolynomialPoint_ideal
    (C : Code n dim ℓ g) (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) (hW : IsUnitary W) (hZ : IsUnitary Z)
    (hencoded : circuitEval L * C.encoding = C.encoding * (W ⊗ₖ Z)) :
    ∀ f, f ∈ circuitIdeal (layoutSupport L) C → actualPolynomialPoint L W Z f = 0 := by
  have hker : circuitIdeal (layoutSupport L) C ≤
      RingHom.ker (actualPolynomialPoint L W Z).toRingHom := by
    apply Ideal.span_le.mpr
    intro f hf
    change actualPolynomialPoint L W Z f = 0
    exact actualPolynomialPoint_relations C L W Z hW hZ hencoded f hf
  intro f hf
  exact hker hf

/-- The actual complex circuit, logical unitary, and gauge unitary give an
algebra-homomorphism point of the coordinate algebra. -/
def actualCircuitPoint
    (C : Code n dim ℓ g) (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) (hW : IsUnitary W) (hZ : IsUnitary Z)
    (hencoded : circuitEval L * C.encoding = C.encoding * (W ⊗ₖ Z)) :
    CircuitCoordinateRing (C := C) (support := layoutSupport L) →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (circuitIdeal (layoutSupport L) C) (actualPolynomialPoint L W Z)
    (actualPolynomialPoint_ideal C L W Z hW hZ hencoded)

@[simp] theorem actualCircuitPoint_quotient
    (C : Code n dim ℓ g) (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) (hW : IsUnitary W) (hZ : IsUnitary Z)
    (hencoded : circuitEval L * C.encoding = C.encoding * (W ⊗ₖ Z))
    (f : CircuitPolynomial (K := ℓ) (g := g) (layoutSupport L)) :
    actualCircuitPoint C L W Z hW hZ hencoded
      (Ideal.Quotient.mk (circuitIdeal (layoutSupport L) C) f) = actualPolynomialPoint L W Z f := by
  exact AlgHom.congr_fun
    (Ideal.Quotient.liftₐ_comp (circuitIdeal (layoutSupport L) C)
      (actualPolynomialPoint L W Z) (actualPolynomialPoint_ideal C L W Z hW hZ hencoded)) f

theorem circuitPointMap_actualCircuitPoint
    (C : Code n dim ℓ g) (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) (hW : IsUnitary W) (hZ : IsUnitary Z)
    (hencoded : circuitEval L * C.encoding = C.encoding * (W ⊗ₖ Z)) :
    circuitPointMap C (layoutSupport L) (actualCircuitPoint C L W Z hW hZ hencoded) =
      actualPolynomialPoint L W Z := by
  exact Ideal.Quotient.liftₐ_comp (circuitIdeal (layoutSupport L) C)
    (actualPolynomialPoint L W Z) (actualPolynomialPoint_ideal C L W Z hW hZ hencoded)

theorem actualCircuitPoint_logical
    (C : Code n dim ℓ g) (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) (hW : IsUnitary W) (hZ : IsUnitary Z)
    (hencoded : circuitEval L * C.encoding = C.encoding * (W ⊗ₖ Z)) :
    solutionLogical C (layoutSupport L) (actualCircuitPoint C L W Z hW hZ hencoded) false = W ∧
      solutionLogical C (layoutSupport L) (actualCircuitPoint C L W Z hW hZ hencoded) true =
        W.conjTranspose := by
  constructor
  · unfold solutionLogical
    rw [circuitPointMap_actualCircuitPoint]
    exact point_logicalPolynomial_forward L W Z
  · unfold solutionLogical
    rw [circuitPointMap_actualCircuitPoint]
    exact point_logicalPolynomial_inverse L W Z

theorem actualCircuitPoint_gauge
    (C : Code n dim ℓ g) (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) (hW : IsUnitary W) (hZ : IsUnitary Z)
    (hencoded : circuitEval L * C.encoding = C.encoding * (W ⊗ₖ Z)) :
    solutionGauge C (layoutSupport L) (actualCircuitPoint C L W Z hW hZ hencoded) false = Z ∧
      solutionGauge C (layoutSupport L) (actualCircuitPoint C L W Z hW hZ hencoded) true =
        Z.conjTranspose := by
  constructor
  · unfold solutionGauge
    rw [circuitPointMap_actualCircuitPoint]
    exact point_gaugePolynomial_forward L W Z
  · unfold solutionGauge
    rw [circuitPointMap_actualCircuitPoint]
    exact point_gaugePolynomial_inverse L W Z

theorem actualCircuitPoint_total
    (C : Code n dim ℓ g) (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) (hW : IsUnitary W) (hZ : IsUnitary Z)
    (hencoded : circuitEval L * C.encoding = C.encoding * (W ⊗ₖ Z)) :
    solutionTotal C (layoutSupport L) (actualCircuitPoint C L W Z hW hZ hencoded) = circuitEval L := by
  unfold solutionTotal
  rw [circuitPointMap_actualCircuitPoint]
  exact point_totalPolynomial L W Z

end CriticalDepth.Manuscript
end -- explicit closure of the original file-level noncomputable section
end Merged_CircuitPoints

/- FourQubitStabilizer -/
section Merged_FourQubitStabilizer
/-!
# The four-element stabilizer of the four-qubit example

The actual subgroup is generated by XXXX and ZZZZ. The range of the explicit
encoding is identified with its simultaneous fixed space through the exact
projector VV† = (I + XXXX + ZZZZ + YYYY)/4.
-/

noncomputable section

namespace CriticalDepth.Manuscript.FourQubit

open Matrix
open scoped BigOperators

private theorem inv_of_involution {G : Type*} [Group G] (x : G) (hx : x * x = 1) :
    x⁻¹ = x := by
  calc
    x⁻¹ = x⁻¹ * (x * x) := by rw [hx, mul_one]
    _ = x := by simp [← mul_assoc]

def kleinFourSubgroup {G : Type*} [Group G] (x z : G)
    (hx : x * x = 1) (hz : z * z = 1) (hc : x * z = z * x) : Subgroup G := by
  have hxxz : x * (x * z) = z := by rw [← mul_assoc, hx, one_mul]
  have hxzz : (x * z) * z = x := by rw [mul_assoc, hz, mul_one]
  have hxzx : (x * z) * x = z := by
    rw [mul_assoc, ← hc, ← mul_assoc, hx, one_mul]
  have hzxz : z * (x * z) = x := by
    rw [← mul_assoc, ← hc, mul_assoc, hz, mul_one]
  have hxzxz : (x * z) * (x * z) = 1 := by
    rw [← mul_assoc, hxzx, hz]
  exact
    { carrier := {u | u = 1 ∨ u = x ∨ u = z ∨ u = x * z}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        rcases ha with rfl | rfl | rfl | rfl <;>
          rcases hb with rfl | rfl | rfl | rfl <;>
          simp [hx, hz, ← hc, hxxz, hxzz, hxzx, hzxz, hxzxz]
      inv_mem' := by
        have hix := inv_of_involution x hx
        have hiz := inv_of_involution z hz
        have hixz := inv_of_involution (x * z) hxzxz
        intro a ha
        rcases ha with rfl | rfl | rfl | rfl <;>
          simp [hix, hiz, hixz, ← hc] }

private theorem mem_kleinFourSubgroup {G : Type*} [Group G] (x z u : G)
    (hx : x * x = 1) (hz : z * z = 1) (hc : x * z = z * x) :
    u ∈ kleinFourSubgroup x z hx hz hc ↔ u = 1 ∨ u = x ∨ u = z ∨ u = x * z := Iff.rfl

def allX : Operator (QubitBasis 4) := pauliMatrix 0 (fun _ => SinglePauli.X)
def allY : Operator (QubitBasis 4) := pauliMatrix 0 (fun _ => SinglePauli.Y)
def allZ : Operator (QubitBasis 4) := pauliMatrix 0 (fun _ => SinglePauli.Z)

theorem allX_sq : allX * allX = 1 := unphased_pauliMatrix_sq _
theorem allZ_sq : allZ * allZ = 1 := unphased_pauliMatrix_sq _

theorem allX_allZ : allX * allZ = allY := by
  have hlocal : SinglePauli.X.matrix * SinglePauli.Z.matrix =
      (-Complex.I) • SinglePauli.Y.matrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [SinglePauli.matrix, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]
  unfold allX allZ allY
  simp only [pauliMatrix_zero_eq_tensorEntries]
  rw [← tensorEntries_mul]
  simp only [hlocal]
  rw [tensorEntries_smul]
  have hphase : (∏ _i : Fin 4, (-Complex.I)) = 1 := by
    norm_num [Fin.prod_univ_succ, Complex.I_mul_I]
  rw [hphase, one_smul]

theorem allZ_allX : allZ * allX = allX * allZ := by
  have hh := unphased_pauliMatrix_commutation
    (fun _ : Fin 4 => SinglePauli.Z) (fun _ => SinglePauli.X)
  have hs : (∏ _i : Fin 4, SinglePauli.Z.commutationSign SinglePauli.X) = (1 : ℂ) := by
    norm_num [SinglePauli.commutationSign, Fin.prod_univ_succ]
  simpa only [allX, allZ, hs, one_smul] using hh

theorem encoding_rangeProjector_entry (x y : QubitBasis 4) :
    (encoding * encoding.conjTranspose) x y =
      (scale * star scale) *
        ∑ j : Fin 4,
          (dirac (word j) x + dirac (complement (word j)) x) *
            (dirac (word j) y + dirac (complement (word j)) y) := by
  classical
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, encoding,
    Matrix.conjTranspose_apply, star_mul, star_add, star_dirac]
  ring

private theorem vector4_eq_iff (a b c d e f g h : Fin 2) :
    (![a, b, c, d] : QubitBasis 4) = ![e, f, g, h] ↔
      a = e ∧ b = f ∧ c = g ∧ d = h := by
  constructor
  · intro heq
    exact ⟨congrFun heq 0, congrFun heq 1, congrFun heq 2, congrFun heq 3⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

private theorem complement_vector4 (a b c d : Fin 2) :
    complement (![a, b, c, d] : QubitBasis 4) = ![1 - a, 1 - b, 1 - c, 1 - d] := by
  funext i
  fin_cases i <;> rfl

theorem encoding_rangeProjector :
    encoding * encoding.conjTranspose = (1 / 4 : ℂ) • (1 + allX + allZ + allY) := by
  classical
  ext x y
  rw [encoding_rangeProjector_entry]
  have hs : scale * star scale = (1 / 2 : ℂ) := by simpa only [mul_comm] using scale_norm
  rw [hs]
  have hx : x = ![x 0, x 1, x 2, x 3] := by
    funext i
    fin_cases i <;> rfl
  have hy : y = ![y 0, y 1, y 2, y 3] := by
    funext i
    fin_cases i <;> rfl
  rw [hx, hy]
  generalize hx0 : x 0 = a0
  generalize hx1 : x 1 = a1
  generalize hx2 : x 2 = a2
  generalize hx3 : x 3 = a3
  generalize hy0 : y 0 = b0
  generalize hy1 : y 1 = b1
  generalize hy2 : y 2 = b2
  generalize hy3 : y 3 = b3
  fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;>
    fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;>
    norm_num [dirac, word, complement_vector4, vector4_eq_iff, allX, allY, allZ, pauliMatrix,
      SinglePauli.matrix, Matrix.one_apply, Fin.sum_univ_succ, Fin.prod_univ_succ]

theorem allX_encoding : allX * encoding = encoding := by
  let P : Operator (QubitBasis 4) := encoding * encoding.conjTranspose
  have hPV : P * encoding = encoding := by
    dsimp [P]
    rw [Matrix.mul_assoc, encoding_isometry, Matrix.mul_one]
  have hXY : allX * allY = allZ := by rw [← allX_allZ, ← mul_assoc, allX_sq, one_mul]
  have hXP : allX * P = P := by
    dsimp [P]
    rw [encoding_rangeProjector, mul_smul_comm]
    congr 1
    simp only [mul_add, mul_one, allX_sq, allX_allZ, hXY]
    abel
  calc
    allX * encoding = allX * (P * encoding) := by rw [hPV]
    _ = (allX * P) * encoding := by simp only [Matrix.mul_assoc]
    _ = encoding := by rw [hXP, hPV]

theorem allZ_encoding : allZ * encoding = encoding := by
  let P : Operator (QubitBasis 4) := encoding * encoding.conjTranspose
  have hPV : P * encoding = encoding := by
    dsimp [P]
    rw [Matrix.mul_assoc, encoding_isometry, Matrix.mul_one]
  have hZY : allZ * allY = allX := by
    rw [← allX_allZ, ← mul_assoc, allZ_allX, mul_assoc, allZ_sq, mul_one]
  have hZP : allZ * P = P := by
    dsimp [P]
    rw [encoding_rangeProjector, mul_smul_comm]
    congr 1
    simp only [mul_add, mul_one, allZ_sq, allZ_allX, allX_allZ, hZY]
    abel
  calc
    allZ * encoding = allZ * (P * encoding) := by rw [hPV]
    _ = (allZ * P) * encoding := by simp only [Matrix.mul_assoc]
    _ = encoding := by rw [hZP, hPV]

def xUnitary : Matrix.unitaryGroup (QubitBasis 4) ℂ :=
  ⟨allX, unphased_pauliMatrix_isUnitary _⟩

def zUnitary : Matrix.unitaryGroup (QubitBasis 4) ℂ :=
  ⟨allZ, unphased_pauliMatrix_isUnitary _⟩

theorem xUnitary_sq : xUnitary * xUnitary = 1 := by
  apply Subtype.ext
  exact allX_sq

theorem zUnitary_sq : zUnitary * zUnitary = 1 := by
  apply Subtype.ext
  exact allZ_sq

theorem xUnitary_commutes_zUnitary : xUnitary * zUnitary = zUnitary * xUnitary := by
  apply Subtype.ext
  exact allZ_allX.symm

def stabilizer : Subgroup (Matrix.unitaryGroup (QubitBasis 4) ℂ) :=
  kleinFourSubgroup xUnitary zUnitary xUnitary_sq zUnitary_sq xUnitary_commutes_zUnitary

theorem mem_stabilizer (U : Matrix.unitaryGroup (QubitBasis 4) ℂ) :
    U ∈ stabilizer ↔ U = 1 ∨ U = xUnitary ∨ U = zUnitary ∨ U = xUnitary * zUnitary :=
  mem_kleinFourSubgroup _ _ _ _ _ _

theorem stabilizer_pauli (U : Matrix.unitaryGroup (QubitBasis 4) ℂ) (hU : U ∈ stabilizer) :
    IsPauli (U : Operator (QubitBasis 4)) := by
  rcases (mem_stabilizer U).mp hU with rfl | rfl | rfl | rfl
  · exact ⟨0, fun _ => .I, allIdentity_pauliMatrix.symm⟩
  · exact ⟨0, fun _ => .X, rfl⟩
  · exact ⟨0, fun _ => .Z, rfl⟩
  · exact ⟨0, fun _ => .Y, allX_allZ⟩

theorem stabilizer_encoding (U : Matrix.unitaryGroup (QubitBasis 4) ℂ) (hU : U ∈ stabilizer) :
    (U : Operator (QubitBasis 4)) * encoding = encoding := by
  rcases (mem_stabilizer U).mp hU with rfl | rfl | rfl | rfl
  · exact Matrix.one_mul encoding
  · exact allX_encoding
  · exact allZ_encoding
  · change (allX * allZ) * encoding = encoding
    rw [Matrix.mul_assoc, allZ_encoding, allX_encoding]

theorem stabilizer_fixedSpace :
    Set.range (fun v => encoding.mulVec v) =
      {v | ∀ U ∈ stabilizer, (U : Operator (QubitBasis 4)).mulVec v = v} := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩ U hU
    have hh := congrArg (fun A : Matrix (QubitBasis 4) (Fin 4 × Fin 1) ℂ => A.mulVec w)
      (stabilizer_encoding U hU)
    simpa only [Matrix.mulVec_mulVec] using hh
  · intro hfixed
    have hx : allX.mulVec v = v := hfixed xUnitary (by rw [mem_stabilizer]; simp)
    have hz : allZ.mulVec v = v := hfixed zUnitary (by rw [mem_stabilizer]; simp)
    have hy : allY.mulVec v = v := by
      rw [← allX_allZ, ← Matrix.mulVec_mulVec, hz, hx]
    have hPv : (encoding * encoding.conjTranspose).mulVec v = v := by
      rw [encoding_rangeProjector]
      simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hx, hz, hy]
      funext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      ring
    refine ⟨encoding.conjTranspose.mulVec v, ?_⟩
    change encoding.mulVec (encoding.conjTranspose.mulVec v) = v
    rw [Matrix.mulVec_mulVec]
    exact hPv

/-- A fully explicit stabilizer-code instance, with no supplied witness premise. -/
theorem isStabilizer : IsStabilizer code := by
  exact ⟨stabilizer, stabilizer_pauli, stabilizer_fixedSpace⟩

theorem original_stabilizer_distance_hypotheses : IsStabilizer code ∧ HasActualDistance code 2 :=
  ⟨isStabilizer, hasActualDistance_two⟩

end CriticalDepth.Manuscript.FourQubit
end -- explicit closure of the original file-level noncomputable section
end Merged_FourQubitStabilizer

/- InsertionDetection -/
section Merged_InsertionDetection
/-!
# Distance detection of the actual two-sided circuit insertions

Every term is obtained from the finite derivative expansion of the real gate
products. The short-cone hypothesis is a numerical bound to be discharged by
the manuscript depth inequality, rather than an assumed generator identity.
-/

noncomputable section

namespace CriticalDepth.Manuscript

open Matrix
open scoped Kronecker

variable {F : Type*} [Field F] [Algebra ℂ F]
variable {n q ℓ g d : ℕ} {dim : Fin n → ℕ}

theorem fieldLayerSequenceEval_append
    (before after : List (FieldLayer (K := F) n dim q)) :
    fieldLayerSequenceEval (before ++ after) =
      fieldLayerSequenceEval after * fieldLayerSequenceEval before := by
  induction before with
  | nil => simp [fieldLayerSequenceEval]
  | cons L before ih =>
      simp only [List.cons_append, fieldLayerSequenceEval, ih, Matrix.mul_assoc]

theorem fieldLayerSequenceInv_append
    (before after : List (FieldLayer (K := F) n dim q)) :
    fieldLayerSequenceInv (before ++ after) =
      fieldLayerSequenceInv before * fieldLayerSequenceInv after := by
  induction before with
  | nil => simp [fieldLayerSequenceInv]
  | cons L before ih =>
      simp only [List.cons_append, fieldLayerSequenceInv, ih, Matrix.mul_assoc]

theorem layerGateInsertionAt_exists_split (D : Derivation ℂ F F)
    (layers : List (FieldLayer (K := F) n dim q))
    (r : Fin layers.length) (j : Fin n) :
    ∃ (before : List (FieldLayer (K := F) n dim q))
      (L : FieldLayer (K := F) n dim q)
      (after : List (FieldLayer (K := F) n dim q)),
      layers = before ++ L :: after ∧
      layerGateInsertionAt D layers r j =
        fieldLayerSequenceEval after *
          (matrixDerivation D (L.gate j).1 * (L.gate j).2) *
            fieldLayerSequenceInv after := by
  revert r
  induction layers with
  | nil => intro r; exact Fin.elim0 r
  | cons L layers ih =>
      intro r
      refine Fin.cases ?_ (fun t => ?_) r
      · exact ⟨[], L, layers, rfl, rfl⟩
      · obtain ⟨before, M, after, heq, hins⟩ := ih t
        refine ⟨L :: before, M, after, ?_, ?_⟩
        · simpa only [List.cons_append] using congrArg (List.cons L) heq
        · exact hins

theorem blockInsertion_mem_gaugeOnly
    (C : Code n dim ℓ g) (hDetect : DetectsBelow C d) (hq : 1 ≤ q)
    (D : Derivation ℂ F F)
    (before : List (FieldLayer (K := F) n dim q))
    (L : FieldLayer (K := F) n dim q)
    (after : List (FieldLayer (K := F) n dim q)) (j : Fin n)
    (W Wi : Matrix (Fin ℓ) (Fin ℓ) F) (Z Zi : Matrix (Fin g) (Fin g) F)
    (hW : W * Wi = 1 ∧ Wi * W = 1) (hZ : Z * Zi = 1 ∧ Zi * Z = 1)
    (hencoded : fieldLayerSequenceEval (before ++ L :: after) *
      C.encoding.map (algebraMap ℂ F) =
      C.encoding.map (algebraMap ℂ F) * (W ⊗ₖ Z))
    (hdual : C.encoding.conjTranspose.map (algebraMap ℂ F) *
      fieldLayerSequenceEval (before ++ L :: after) =
      (W ⊗ₖ Z) * C.encoding.conjTranspose.map (algebraMap ℂ F))
    (hshort : q ^ (after.length + 1) < d ∨ q ^ (before.length + 1) < d) :
    fieldLayerSequenceEval after *
      (matrixDerivation D (L.gate j).1 * (L.gate j).2) *
        fieldLayerSequenceInv after ∈ gaugeOnlySubmodule (K := F) C := by
  let S := L.layout.support j
  let O := matrixDerivation D (L.gate j).1 * (L.gate j).2
  let H := fieldLayerSequenceEval after * O * fieldLayerSequenceInv after
  change H ∈ gaugeOnlySubmodule (K := F) C
  rcases hshort with hforward | hbackward
  · have hcard : (fieldLayerSequenceCone after S).card < d := by
      calc
        (fieldLayerSequenceCone after S).card ≤ q ^ after.length * S.card :=
          fieldLayerSequenceCone_card_le after S hq
        _ ≤ q ^ after.length * q := Nat.mul_le_mul_left _ (L.layout.arity j)
        _ = q ^ (after.length + 1) := (pow_succ q after.length).symm
        _ < d := hforward
    exact supportedSpan_le_gaugeOnlySubmodule C hDetect _ hcard
      (fieldLayerSequence_conjugate_mem after S (L.logarithmic_gate_mem D j))
  · have hcard : (fieldLayerSequenceBackwardCone before S).card < d := by
      calc
        (fieldLayerSequenceBackwardCone before S).card ≤ q ^ before.length * S.card :=
          fieldLayerSequenceBackwardCone_card_le before S hq
        _ ≤ q ^ before.length * q := Nat.mul_le_mul_left _ (L.layout.arity j)
        _ = q ^ (before.length + 1) := (pow_succ q before.length).symm
        _ < d := hbackward
    have hlocal : L.evalInv * O * L.eval ∈ supportedSpan (K := F) S :=
      L.backward_conjugated_logarithmic_gate_mem D j
    have hb : fieldLayerSequenceInv before * (L.evalInv * O * L.eval) *
        fieldLayerSequenceEval before ∈ gaugeOnlySubmodule (K := F) C :=
      supportedSpan_le_gaugeOnlySubmodule C hDetect _ hcard
        (fieldLayerSequence_inverse_conjugate_mem before S hlocal)
    obtain ⟨N, hN⟩ := hb
    let E := C.encoding.conjTranspose.map (algebraMap ℂ F)
    let V := C.encoding.map (algebraMap ℂ F)
    let U := fieldLayerSequenceEval (before ++ L :: after)
    let Ui := fieldLayerSequenceInv (before ++ L :: after)
    have ha := fieldLayerSequence_mutual_inverse after
    have hu := fieldLayerSequence_mutual_inverse (before ++ L :: after)
    have hframe : E * Ui * H * U * V = (1 : Matrix (Fin ℓ) (Fin ℓ) F) ⊗ₖ N := by
      calc
        E * Ui * H * U * V =
            E * (fieldLayerSequenceInv before * L.evalInv *
              (fieldLayerSequenceInv after * fieldLayerSequenceEval after) * O *
              (fieldLayerSequenceInv after * fieldLayerSequenceEval after) *
              L.eval * fieldLayerSequenceEval before) * V := by
          simp only [U, Ui, H, fieldLayerSequenceEval_append, fieldLayerSequenceInv_append,
            fieldLayerSequenceEval, fieldLayerSequenceInv, Matrix.mul_assoc]
        _ = E * fieldLayerSequenceInv before * (L.evalInv * O * L.eval) *
            fieldLayerSequenceEval before * V := by
          rw [ha.2]
          simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
        _ = (1 : Matrix (Fin ℓ) (Fin ℓ) F) ⊗ₖ N := by
          simpa only [E, V, Matrix.mul_assoc] using hN
    refine ⟨Z * N * Zi, ?_⟩
    exact algebraic_gauge_frame_transfer E V U Ui H W Wi Z Zi N
      hu.1 hu.2 hW.1 hW.2 hZ.1 hZ.2 hencoded hdual hframe

theorem fieldLayerSequence_derivative_mem_gaugeOnly
    (C : Code n dim ℓ g) (hDetect : DetectsBelow C d) (hq : 1 ≤ q)
    (D : Derivation ℂ F F) (layers : List (FieldLayer (K := F) n dim q))
    (W Wi : Matrix (Fin ℓ) (Fin ℓ) F) (Z Zi : Matrix (Fin g) (Fin g) F)
    (hW : W * Wi = 1 ∧ Wi * W = 1) (hZ : Z * Zi = 1 ∧ Zi * Z = 1)
    (hencoded : fieldLayerSequenceEval layers * C.encoding.map (algebraMap ℂ F) =
      C.encoding.map (algebraMap ℂ F) * (W ⊗ₖ Z))
    (hdual : C.encoding.conjTranspose.map (algebraMap ℂ F) * fieldLayerSequenceEval layers =
      (W ⊗ₖ Z) * C.encoding.conjTranspose.map (algebraMap ℂ F))
    (hshort : ∀ before L after, layers = before ++ L :: after →
      q ^ (after.length + 1) < d ∨ q ^ (before.length + 1) < d) :
    matrixDerivation D (fieldLayerSequenceEval layers) * fieldLayerSequenceInv layers ∈
      gaugeOnlySubmodule (K := F) C := by
  rw [fieldLayerSequence_logarithmic_derivative_eq_sum]
  apply (gaugeOnlySubmodule (K := F) C).sum_mem
  intro r _
  apply (gaugeOnlySubmodule (K := F) C).sum_mem
  intro j _
  obtain ⟨before, L, after, heq, hins⟩ := layerGateInsertionAt_exists_split D layers r j
  rw [hins]
  apply blockInsertion_mem_gaugeOnly C hDetect hq D before L after j W Wi Z Zi hW hZ
  · simpa only [heq] using hencoded
  · simpa only [heq] using hdual
  · exact hshort before L after heq

end CriticalDepth.Manuscript
end -- explicit closure of the original file-level noncomputable section
end Merged_InsertionDetection

/- PauliSynthesis -/
section Merged_PauliSynthesis
/-!
# Iterated compression and actual critical-depth Pauli-rotation circuits

All layers act on the same n physical qubits. The synthesis consists of
compression, one supported middle gate, and the reverse adjoint compression
sequence. List-to-circuit packing preserves the actual evaluated matrix.
-/

noncomputable section

namespace CriticalDepth.Manuscript

open Matrix

variable {n q : ℕ} {dim : Fin n → ℕ}

def circuitOfLayers (layers : List (Layer n dim q)) : Circuit n dim q layers.length :=
  fun i => layers[i.val]

theorem circuitOfLayers_list (layers : List (Layer n dim q)) :
    List.ofFn (circuitOfLayers layers) = layers := by
  exact List.ofFn_getElem

theorem circuitOfLayers_eval (layers : List (Layer n dim q)) :
    circuitEval (circuitOfLayers layers) = layerSequenceEval layers := by
  have hm' : List.ofFn (fun i => (circuitOfLayers layers i).eval) =
      layers.map Layer.eval := by
    exact List.ofFn_getElem_eq_map layers Layer.eval
  unfold circuitEval
  rw [hm']
  exact (layerSequenceEval_eq_reverse_prod layers).symm

theorem circuitEval_cast {h h' : ℕ} (e : h = h') (c : Circuit n dim q h) :
    circuitEval (e ▸ c : Circuit n dim q h') = circuitEval c := by
  cases e
  rfl

theorem compressedWeight_shift (q w r : ℕ) :
    Arithmetic.compressedWeight q (Arithmetic.ceilDiv w q) r =
      Arithmetic.compressedWeight q w (r + 1) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Arithmetic.compressedWeight, ih]

/-- Iteration realizes the exact arithmetic support recurrence on the original register. -/
theorem pauli_compression_sequence (q : ℕ) (hq : 1 ≤ q)
    (p : Fin n → SinglePauli) (r : ℕ) :
    ∃ layers : List (Layer n (fun _ => 2) q), ∃ p' : Fin n → SinglePauli,
      layers.length = r ∧
      layerSequenceEval layers * pauliMatrix (0 : Fin 4) p * star (layerSequenceEval layers) =
        pauliMatrix (0 : Fin 4) p' ∧
      (pauliSupport p').card = Arithmetic.compressedWeight q (pauliSupport p).card r := by
  classical
  induction r generalizing p with
  | zero =>
      refine ⟨[], p, rfl, ?_, rfl⟩
      simp [layerSequenceEval]
  | succ r ih =>
      obtain ⟨p₁, L, hL, hwL⟩ := pauli_compression_layer q hq p
      obtain ⟨layers, p', hlen, hconj, hweight⟩ := ih p₁
      refine ⟨L :: layers, p', by simp [hlen], ?_, ?_⟩
      · calc
          layerSequenceEval (L :: layers) * pauliMatrix (0 : Fin 4) p *
              star (layerSequenceEval (L :: layers)) =
            layerSequenceEval layers *
              (L.eval * pauliMatrix (0 : Fin 4) p * star L.eval) *
                star (layerSequenceEval layers) := by
              simp only [layerSequenceEval, star_mul, mul_assoc]
          _ = pauliMatrix (0 : Fin 4) p' := by rw [hL, hconj]
      · calc
          (pauliSupport p').card = Arithmetic.compressedWeight q (pauliSupport p₁).card r := hweight
          _ = Arithmetic.compressedWeight q (Arithmetic.ceilDiv (pauliSupport p).card q) r := by
            rw [hwL]
          _ = Arithmetic.compressedWeight q (pauliSupport p).card (r + 1) :=
            compressedWeight_shift q (pauliSupport p).card r

theorem pauli_compression_to_arity (q : ℕ) (hq : 2 ≤ q)
    (p : Fin n → SinglePauli) (hd : 2 ≤ (pauliSupport p).card) :
    ∃ layers : List (Layer n (fun _ => 2) q), ∃ p' : Fin n → SinglePauli,
      layers.length = Nat.clog q (pauliSupport p).card - 1 ∧
      layerSequenceEval layers * pauliMatrix (0 : Fin 4) p * star (layerSequenceEval layers) =
        pauliMatrix (0 : Fin 4) p' ∧
      (pauliSupport p').card ≤ q := by
  obtain ⟨layers, p', hlen, hconj, hweight⟩ :=
    pauli_compression_sequence q (by omega) p (Nat.clog q (pauliSupport p).card - 1)
  refine ⟨layers, p', hlen, hconj, ?_⟩
  rw [hweight]
  exact Arithmetic.compressedWeight_at_clog_pred_le q (pauliSupport p).card hq hd

theorem affine_uncompress {α : Type*} [Fintype α] [DecidableEq α]
    (C P Q : Operator α) (hC : IsUnitary C) (hconj : C * P * star C = Q)
    (a b : ℂ) : star C * affine Q a b * C = affine P a b := by
  have hback : star C * Q * C = P := by
    calc
      star C * Q * C = star C * (C * P * star C) * C := by rw [hconj]
      _ = (star C * C) * P * (star C * C) := by simp only [mul_assoc]
      _ = P := by rw [hC.1, one_mul, mul_one]
  calc
    star C * affine Q a b * C =
        a • (star C * C) + b • (star C * Q * C) := by
      simp only [affine, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one]
    _ = affine P a b := by rw [hC.1, hback]; rfl

/-- A supported unitary middle factor gives one actual compress/rotate/uncompute sequence. -/
theorem affine_synthesis_from_compression
    (layers : List (Layer n (fun _ => 2) q)) (p p' : Fin n → SinglePauli)
    (hn : 0 < n)
    (hconj : layerSequenceEval layers * pauliMatrix (0 : Fin 4) p *
      star (layerSequenceEval layers) = pauliMatrix (0 : Fin 4) p')
    (hweight : (pauliSupport p').card ≤ q) (a b : ℂ)
    (hmid : IsUnitary (affine (pauliMatrix (0 : Fin 4) p') a b)) :
    ∃ output : List (Layer n (fun _ => 2) q),
      output.length = 2 * layers.length + 1 ∧
      layerSequenceEval output = affine (pauliMatrix (0 : Fin 4) p) a b := by
  classical
  let S := pauliSupport p'
  let M := affine (pauliMatrix (0 : Fin 4) p') a b
  have hsupported : SupportedOn M S :=
    (pauliMatrix_supportedOn_pauliSupport p').affine a b
  let middle := singleGateLayer hn S M hweight hsupported hmid
  let output := layers ++ [middle] ++ layers.reverse.map Layer.adjoint
  refine ⟨output, ?_, ?_⟩
  · simp only [output, List.length_append, List.length_singleton, List.length_map,
      List.length_reverse]
    omega
  · calc
      layerSequenceEval output = star (layerSequenceEval layers) * M * layerSequenceEval layers := by
        have huncompute : layerSequenceEval (layers.map Layer.adjoint).reverse =
            star (layerSequenceEval layers) := by
          simpa only [List.map_reverse] using layerSequenceEval_reverse_adjoint layers
        simp [output, middle, layerSequenceEval_append, huncompute,
          layerSequenceEval, singleGateLayer_eval, mul_assoc]
      _ = affine (pauliMatrix (0 : Fin 4) p) a b :=
        affine_uncompress _ _ _ (layerSequenceEval_isUnitary layers) hconj a b

private theorem positive_sites_of_pauli_distance (p : Fin n → SinglePauli)
    (hd : 2 ≤ (pauliSupport p).card) : 0 < n := by
  have hcard : (pauliSupport p).card ≤ n := by
    calc
      (pauliSupport p).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  omega

/-- One compression works for every admissible affine middle gate at the critical depth. -/
theorem pauli_affine_synthesis_data (q : ℕ) (hq : 2 ≤ q)
    (p : Fin n → SinglePauli) (hd : 2 ≤ (pauliSupport p).card) :
    ∃ p' : Fin n → SinglePauli, (pauliSupport p').card ≤ q ∧
      ∀ a b : ℂ, IsUnitary (affine (pauliMatrix (0 : Fin 4) p') a b) →
        ∃ c : Circuit n (fun _ => 2) q (Arithmetic.criticalDepth q (pauliSupport p).card),
          circuitEval c = affine (pauliMatrix (0 : Fin 4) p) a b := by
  classical
  obtain ⟨layers, p', hlen, hconj, hweight⟩ := pauli_compression_to_arity q hq p hd
  refine ⟨p', hweight, ?_⟩
  intro a b hmid
  obtain ⟨output, houtlen, heval⟩ := affine_synthesis_from_compression layers p p'
    (positive_sites_of_pauli_distance p hd) hconj hweight a b hmid
  have hm : 0 < Nat.clog q (pauliSupport p).card :=
    Arithmetic.clog_pos_of_two_le q (pauliSupport p).card hq hd
  have hcritical : output.length = Arithmetic.criticalDepth q (pauliSupport p).card := by
    rw [houtlen, hlen]
    unfold Arithmetic.criticalDepth
    omega
  refine ⟨hcritical ▸ circuitOfLayers output, ?_⟩
  rw [circuitEval_cast, circuitOfLayers_eval]
  exact heval

/-- Every continuous Pauli rotation is realized by an actual critical-depth circuit. -/
theorem pauli_rotation_synthesis (q : ℕ) (hq : 2 ≤ q)
    (p : Fin n → SinglePauli) (hd : 2 ≤ (pauliSupport p).card) (t : ℝ) :
    ∃ c : Circuit n (fun _ => 2) q (Arithmetic.criticalDepth q (pauliSupport p).card),
      circuitEval c = rotation (pauliMatrix (0 : Fin 4) p) t := by
  obtain ⟨p', _hweight, hsynth⟩ := pauli_affine_synthesis_data q hq p hd
  have hmid := rotation_isUnitary (unphased_pauliMatrix_selfAdjoint p')
    (unphased_pauliMatrix_sq p') t
  simpa only [rotation] using hsynth (Real.cos t : ℂ) (Complex.I * (Real.sin t : ℂ)) hmid

/-- The explicit projectively injective rational family has the same exact depth. -/
theorem pauli_rationalRotation_synthesis (q : ℕ) (hq : 2 ≤ q)
    (p : Fin n → SinglePauli) (hd : 2 ≤ (pauliSupport p).card) (r : ℕ) :
    ∃ c : Circuit n (fun _ => 2) q (Arithmetic.criticalDepth q (pauliSupport p).card),
      circuitEval c = rationalRotation (pauliMatrix (0 : Fin 4) p) r := by
  obtain ⟨p', _hweight, hsynth⟩ := pauli_affine_synthesis_data q hq p hd
  have hmid := rationalRotation_isUnitary (unphased_pauliMatrix_selfAdjoint p')
    (unphased_pauliMatrix_sq p') r
  simpa only [rationalRotation] using
    hsynth (rationalScale r) (rationalScale r * Complex.I * (r : ℂ)) hmid

end CriticalDepth.Manuscript
end -- explicit closure of the original file-level noncomputable section
end Merged_PauliSynthesis

/- TheoremOne -/
section Merged_TheoremOne
/-!
# Finiteness for the declared bounded-depth circuit model

The proof derives the algebraic derivative identities from actual tensor
support, distance detection, inverse pairs, and the encoded action. It then
uses the Noetherian coordinate algebra and the faithful projective-coordinate
map. Only the finite support arrangements are enumerated; circuit matrices
themselves remain arbitrary.

The final proposition is the existing `Manuscript.theoremOne`, whose layers
have `Fin n` slots. The separate normalization from arbitrary finite gate
lists to this declared circuit model is not supplied by this module.
-/

noncomputable section

namespace CriticalDepth.Manuscript

open Matrix
open scoped BigOperators Kronecker

private theorem theoremOne_pow_mono (q a b : ℕ) (hq : 1 ≤ q) (hab : a ≤ b) :
    q ^ a ≤ q ^ b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add]
  have hk : 1 ≤ q ^ k := by
    have hpos : 0 < q ^ k := pow_pos (by omega : 0 < q) k
    omega
  simpa only [mul_one] using Nat.mul_le_mul_left (q ^ a) hk

theorem theoremOne_split_short (q d h before after : ℕ)
    (hq : 1 ≤ q) (hcone : q ^ Arithmetic.ceilHalf h < d)
    (hcounts : before + 1 + after = h) :
    q ^ (after + 1) < d ∨ q ^ (before + 1) < d := by
  by_cases hb : before + 1 ≤ Arithmetic.ceilHalf h
  · exact Or.inr ((theoremOne_pow_mono q _ _ hq hb).trans_lt hcone)
  · have ha : after + 1 ≤ Arithmetic.ceilHalf h := by
      unfold Arithmetic.ceilHalf at *
      omega
    exact Or.inl ((theoremOne_pow_mono q _ _ hq ha).trans_lt hcone)

variable {n ℓ g d q h : ℕ} {dim : Fin n → ℕ}

/-- The derivative premise of the algebraic finite-image theorem is proved
from the actual code, distance, layout, and numerical cone bound. -/
theorem circuitPoint_projective_derivation_zero
    (C : Code n dim ℓ g) (hDetect : DetectsBelow C d) (hg : 1 ≤ g)
    (hq : 1 ≤ q) (hcone : q ^ Arithmetic.ceilHalf h < d)
    (L : Fin h → Layer n dim q)
    {𝕂 : Type*} [Field 𝕂] [Algebra ℂ 𝕂]
    (ψ : CircuitCoordinateRing (C := C) (support := layoutSupport L) →ₐ[ℂ] 𝕂)
    (D : Derivation ℂ 𝕂 𝕂) :
    ∀ a b c e : Fin ℓ,
      D (solutionLogical C (layoutSupport L) ψ false a b *
        solutionLogical C (layoutSupport L) ψ true c e) = 0 := by
  letI : Nonempty (Fin g) := ⟨⟨0, by omega⟩⟩
  let layers := List.ofFn (solutionFieldLayer C L ψ)
  let W := solutionLogical C (layoutSupport L) ψ false
  let Wi := solutionLogical C (layoutSupport L) ψ true
  let Z := solutionGauge C (layoutSupport L) ψ false
  let Zi := solutionGauge C (layoutSupport L) ψ true
  let E := C.encoding.conjTranspose.map (algebraMap ℂ 𝕂)
  let V := C.encoding.map (algebraMap ℂ 𝕂)
  have hW : W * Wi = 1 ∧ Wi * W = 1 := solutionLogical_inverse C (layoutSupport L) ψ
  have hZ : Z * Zi = 1 ∧ Zi * Z = 1 := solutionGauge_inverse C (layoutSupport L) ψ
  have hencoded : fieldLayerSequenceEval layers * V = V * (W ⊗ₖ Z) := by
    simpa only [layers, V, W, Z, solutionTotal_eq_fieldLayerSequence] using
      solution_encoding C (layoutSupport L) ψ
  have hdual : E * fieldLayerSequenceEval layers = (W ⊗ₖ Z) * E := by
    simpa only [layers, E, W, Z, solutionTotal_eq_fieldLayerSequence] using
      solution_encoding_dual C (layoutSupport L) ψ
  have hshort : ∀ before M after, layers = before ++ M :: after →
      q ^ (after.length + 1) < d ∨ q ^ (before.length + 1) < d := by
    intro before M after heq
    have hlen := congrArg List.length heq
    simp only [layers, List.length_ofFn, List.length_append, List.length_cons] at hlen
    apply theoremOne_split_short q d h before.length after.length hq hcone
    omega
  have hcompression := fieldLayerSequence_derivative_mem_gaugeOnly
    C hDetect hq D layers W Wi Z Zi hW hZ hencoded hdual hshort
  obtain ⟨M, hM⟩ := hcompression
  have hEV : E * V = 1 := solution_encoding_isometry (𝕂 := 𝕂) C
  have hE : matrixDerivation D E = 0 := matrixDerivation_constant D _
  have hV : matrixDerivation D V = 0 := matrixDerivation_constant D _
  have hU := fieldLayerSequence_mutual_inverse layers
  exact encoded_projective_coordinates_derivation_zero D E V
    (fieldLayerSequenceEval layers) (fieldLayerSequenceInv layers) W Wi Z Zi M
    hEV hE hV hU.1 hU.2 hW.1 hW.2 hZ.1 hZ.2 hencoded hdual hM

abbrev LogicalCoordinateIndex (ℓ : ℕ) := (Fin ℓ × Fin ℓ) × (Fin ℓ × Fin ℓ)

/-- These are precisely the entries of conjugation when the inverse
logical coordinates are evaluated at the adjoint. -/
def circuitLogicalCoordinate (C : Code n dim ℓ g)
    (support : GateIndex n h → Finset (Fin n)) (i : LogicalCoordinateIndex ℓ) :
    CircuitCoordinateRing (C := C) (support := support) :=
  Ideal.Quotient.mk (circuitIdeal support C)
    (logicalPolynomial support false i.1.1 i.2.1 *
      logicalPolynomial support true i.2.2 i.1.2)

def circuitConjugationCoordinates (C : Code n dim ℓ g)
    (support : GateIndex n h → Finset (Fin n))
    {𝕂 : Type*} [Field 𝕂] [Algebra ℂ 𝕂]
    (ψ : CircuitCoordinateRing (C := C) (support := support) →ₐ[ℂ] 𝕂) :
    Matrix (Fin ℓ × Fin ℓ) (Fin ℓ × Fin ℓ) 𝕂 :=
  fun p r => ψ (circuitLogicalCoordinate C support (p, r))

theorem circuitConjugationCoordinates_apply (C : Code n dim ℓ g)
    (support : GateIndex n h → Finset (Fin n))
    {𝕂 : Type*} [Field 𝕂] [Algebra ℂ 𝕂]
    (ψ : CircuitCoordinateRing (C := C) (support := support) →ₐ[ℂ] 𝕂)
    (p r : Fin ℓ × Fin ℓ) :
    circuitConjugationCoordinates C support ψ p r =
      solutionLogical C support ψ false p.1 r.1 *
        solutionLogical C support ψ true r.2 p.2 := by
  change circuitPointMap C support ψ
      (logicalPolynomial support false p.1 r.1 * logicalPolynomial support true r.2 p.2) = _
  rw [map_mul]
  rfl

theorem circuitConjugationCoordinates_range_finite
    (C : Code n dim ℓ g) (hDetect : DetectsBelow C d) (hg : 1 ≤ g)
    (hq : 1 ≤ q) (hcone : q ^ Arithmetic.ceilHalf h < d)
    (L : Fin h → Layer n dim q) :
    (Set.range (circuitConjugationCoordinates (𝕂 := ℂ) C (layoutSupport L))).Finite := by
  let R := CircuitCoordinateRing (C := C) (support := layoutSupport L)
  let coords : LogicalCoordinateIndex ℓ → R := circuitLogicalCoordinate C (layoutSupport L)
  have hflat : (Set.range fun ψ : R →ₐ[ℂ] ℂ => fun i => ψ (coords i)).Finite := by
    apply evaluation_image_finite_of_all_field_derivations ℂ R coords
    intro 𝕂 _ _ ψ i D
    rcases i with ⟨⟨a, e⟩, ⟨b, c⟩⟩
    change D (circuitPointMap C (layoutSupport L) ψ
      (logicalPolynomial (layoutSupport L) false a b *
        logicalPolynomial (layoutSupport L) true c e)) = 0
    rw [map_mul]
    exact circuitPoint_projective_derivation_zero C hDetect hg hq hcone L ψ D a b c e
  let unflatten : (LogicalCoordinateIndex ℓ → ℂ) → Operator (Fin ℓ × Fin ℓ) :=
    fun f p r => f (p, r)
  apply (hflat.image unflatten).subset
  rintro A ⟨ψ, rfl⟩
  exact ⟨(fun i => ψ (coords i)), ⟨ψ, rfl⟩, rfl⟩

theorem circuitConjugationCoordinates_actualCircuitPoint
    (C : Code n dim ℓ g) (L : Fin h → Layer n dim q)
    (W : Operator (Fin ℓ)) (Z : Operator (Fin g)) (hW : IsUnitary W) (hZ : IsUnitary Z)
    (hencoded : circuitEval L * C.encoding = C.encoding * (W ⊗ₖ Z)) :
    circuitConjugationCoordinates C (layoutSupport L)
      (actualCircuitPoint C L W Z hW hZ hencoded) = conjugationCoordinates W := by
  ext p r
  rw [circuitConjugationCoordinates_apply,
    (actualCircuitPoint_logical C L W Z hW hZ hencoded).1,
    (actualCircuitPoint_logical C L W Z hW hZ hencoded).2]
  rfl

/-- Logical matrices realized by any circuit with one specified support
arrangement. Gate values are unrestricted. -/
def supportLogicalMatrices (C : Code n dim ℓ g) (q : ℕ)
    (support : GateIndex n h → Finset (Fin n)) : Set (Operator (Fin ℓ)) :=
  {W | ∃ L : Circuit n dim q h,
    layoutSupport L = support ∧ Implements C (circuitEval L) W}

theorem supportLogicalMatrices_projective_finite
    (C : Code n dim ℓ g) (hDetect : DetectsBelow C d) (hℓ : 2 ≤ ℓ) (hg : 1 ≤ g)
    (hq : 1 ≤ q) (hcone : q ^ Arithmetic.ceilHalf h < d)
    (support : GateIndex n h → Finset (Fin n)) :
    (projectiveClass '' supportLogicalMatrices C q support).Finite := by
  classical
  letI : Nonempty (Fin ℓ) := ⟨⟨0, by omega⟩⟩
  apply finite_projectiveImage_of_finite_conjugationCoordinates
    (supportLogicalMatrices C q support)
  · rintro W ⟨L, _hSupport, hImpl⟩
    exact hImpl.1
  · by_cases hreal : ∃ L : Circuit n dim q h, layoutSupport L = support
    · obtain ⟨L₀, rfl⟩ := hreal
      apply (circuitConjugationCoordinates_range_finite C hDetect hg hq hcone L₀).subset
      rintro A ⟨W, hW, rfl⟩
      obtain ⟨L, hSupport, hImpl⟩ := hW
      obtain ⟨hWU, Z, hZU, hencoded⟩ := hImpl
      rw [← hSupport]
      exact ⟨actualCircuitPoint C L W Z hWU hZU hencoded,
        circuitConjugationCoordinates_actualCircuitPoint C L W Z hWU hZU hencoded⟩
    · apply (Set.finite_empty : (∅ : Set (Operator (Fin ℓ × Fin ℓ))).Finite).subset
      rintro A ⟨W, ⟨L, hSupport, _hImpl⟩, _hA⟩
      exact False.elim (hreal ⟨L, hSupport⟩)

/-- Finiteness for every support arrangement under the numerical cone
criterion, including arbitrary finite unary depth. -/
theorem logicalImage_finite_of_cone
    (C : Code n dim ℓ g) (hDetect : DetectsBelow C d) (hℓ : 2 ≤ ℓ) (hg : 1 ≤ g)
    (hq : 1 ≤ q) (hcone : q ^ Arithmetic.ceilHalf h < d) :
    (logicalImage C q h).Finite := by
  classical
  have hEach : ∀ support : GateIndex n h → Finset (Fin n),
      (projectiveClass '' supportLogicalMatrices C q support).Finite :=
    supportLogicalMatrices_projective_finite C hDetect hℓ hg hq hcone
  have hUnion :
      (⋃ support : GateIndex n h → Finset (Fin n),
        projectiveClass '' supportLogicalMatrices C q support).Finite :=
    Set.finite_iUnion hEach
  apply hUnion.subset
  rintro a ⟨L, W, hImpl, rfl⟩
  apply Set.mem_iUnion.mpr
  exact ⟨layoutSupport L, W, ⟨L, rfl, hImpl⟩, rfl⟩

/-- The full proposition recorded as `Manuscript.theoremOne`, with its
original dimension, distance, depth, and arity guards. -/
theorem theoremOne_proved : theoremOne := by
  intro n ℓ g d dim _hn hℓ hg hd C hDetect q h hdepth
  rcases hdepth with ⟨hq, hh⟩ | hq
  · exact logicalImage_finite_of_cone C hDetect hℓ hg (by omega)
      ((Arithmetic.below_threshold_iff q d h hq).mp hh)
  · subst q
    exact logicalImage_finite_of_cone C hDetect hℓ hg (by decide)
      (Arithmetic.unary_cone_bound d h hd)

/-- Non-density of the same logical image in the actual projective
unitary quotient, with exactly the declared Theorem 1 hypotheses. -/
theorem theoremOne_nondense
    (n ℓ g d : ℕ) (dim : Fin n → ℕ) (hn : 1 ≤ n) (hℓ : 2 ≤ ℓ)
    (hg : 1 ≤ g) (hd : 2 ≤ d) (C : Code n dim ℓ g) (hDetect : DetectsBelow C d)
    (q h : ℕ) (hdepth : (2 ≤ q ∧ h < Arithmetic.criticalDepth q d) ∨ q = 1) :
    ¬ Dense (projectiveUnitaryToOperator (Fin ℓ) ⁻¹' logicalImage C q h) :=
  logicalImage_not_dense_in_projectiveUnitary C hℓ
    (theoremOne_proved n ℓ g d dim hn hℓ hg hd C hDetect q h hdepth)

end CriticalDepth.Manuscript
end -- explicit closure of the original file-level noncomputable section
end Merged_TheoremOne

/- TheoremTwoReduction -/
section Merged_TheoremTwoReduction
/-!
# The stabilizer upper construction and the explicit reduction of Theorem 2

The continuous subgroup and infinite image are constructed from the original
stabilizer and actual-distance assumptions. The final equality is explicitly
conditional on `theoremOne`; this module does not present that premise as a
closed proof of the first manuscript theorem.
-/

noncomputable section

namespace CriticalDepth.Manuscript

open Matrix
open scoped Kronecker

variable {n ℓ g d k q : ℕ} {dim : Fin n → ℕ}

/-- The canonical subspace logical matrix has an exact identity gauge factor. -/
theorem stabilizer_exact_logicalPauli
    (C : Code n (fun _ => 2) (2 ^ k) 1)
    (hstabilizer : IsStabilizer C) (hdistance : HasActualDistance C d) :
    ∃ (p : Fin n → SinglePauli) (W : Operator (Fin (2 ^ k))),
      (pauliSupport p).card = d ∧
      pauliMatrix (0 : Fin 4) p * C.encoding =
        C.encoding * (W ⊗ₖ (1 : Operator (Fin 1))) ∧
      star W = W ∧ W * W = 1 ∧ ¬ IsScalar W := by
  classical
  obtain ⟨p, hcard, hnongauge⟩ := actualDistance_exists_nongauge_unphasedPauli C hdistance
  obtain ⟨S, hpauli, hspace⟩ := hstabilizer
  let P := pauliMatrix (0 : Fin 4) p
  have hcomm := pauli_commutes_stabilizer_of_nongauge C S hpauli hspace p hnongauge
  have hpreserve := code_preservation_of_stabilizer_commutation C S hspace P hcomm
  let W := subspaceLogicalMatrix C P
  have hself : star W = W :=
    subspaceLogicalMatrix_selfAdjoint C P (unphased_pauliMatrix_selfAdjoint p)
  have hsq : W * W = 1 :=
    subspaceLogicalMatrix_sq_of_preserving C P (unphased_pauliMatrix_sq p) hpreserve
  refine ⟨p, W, hcard, ?_, hself, hsq,
    subspaceLogicalMatrix_nonscalar_of_nongauge C P hnongauge⟩
  exact hpreserve.trans (congrArg (fun A => C.encoding * A)
    (subspaceCompression_eq_kronecker C P))

theorem affine_encoding_subspace (C : Code n dim ℓ 1)
    (P : Operator (PhysicalBasis n dim)) (W : Operator (Fin ℓ))
    (hencoded : P * C.encoding = C.encoding * (W ⊗ₖ (1 : Operator (Fin 1))))
    (a b : ℂ) :
    affine P a b * C.encoding =
      C.encoding * (affine W a b ⊗ₖ (1 : Operator (Fin 1))) := by
  have htensor : affine W a b ⊗ₖ (1 : Operator (Fin 1)) =
      affine (W ⊗ₖ (1 : Operator (Fin 1))) a b := by
    simp only [affine, Matrix.add_kronecker, Matrix.smul_kronecker,
      Matrix.one_kronecker_one]
  calc
    affine P a b * C.encoding = a • C.encoding + b • (P * C.encoding) := by
      simp only [affine, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
    _ = C.encoding * affine (W ⊗ₖ (1 : Operator (Fin 1))) a b := by
      rw [hencoded]
      simp only [affine, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    _ = C.encoding * (affine W a b ⊗ₖ (1 : Operator (Fin 1))) :=
      congrArg (fun A => C.encoding * A) htensor.symm

theorem implements_rotation_subspace (C : Code n dim ℓ 1)
    (P : Operator (PhysicalBasis n dim)) (W : Operator (Fin ℓ))
    (hencoded : P * C.encoding = C.encoding * (W ⊗ₖ (1 : Operator (Fin 1))))
    (hself : star W = W) (hsq : W * W = 1) (t : ℝ) :
    Implements C (rotation P t) (rotation W t) := by
  refine ⟨rotation_isUnitary hself hsq t, 1, isUnitary_one, ?_⟩
  exact affine_encoding_subspace C P W hencoded (Real.cos t : ℂ)
    (Complex.I * (Real.sin t : ℂ))

theorem implements_rationalRotation_subspace (C : Code n dim ℓ 1)
    (P : Operator (PhysicalBasis n dim)) (W : Operator (Fin ℓ))
    (hencoded : P * C.encoding = C.encoding * (W ⊗ₖ (1 : Operator (Fin 1))))
    (hself : star W = W) (hsq : W * W = 1) (r : ℕ) :
    Implements C (rationalRotation P r) (rationalRotation W r) := by
  refine ⟨rationalRotation_isUnitary hself hsq r, 1, isUnitary_one, ?_⟩
  exact affine_encoding_subspace C P W hencoded (rationalScale r)
    (rationalScale r * Complex.I * (r : ℂ))

/-- Both upper-endpoint conclusions follow from the original stabilizer hypotheses. -/
theorem stabilizer_critical_logical_image (C : Code n (fun _ => 2) (2 ^ k) 1)
    (_hk : 1 ≤ k) (hd : 2 ≤ d) (hq : 2 ≤ q)
    (hstabilizer : IsStabilizer C) (hdistance : HasActualDistance C d) :
    (logicalImage C q (Arithmetic.criticalDepth q d)).Infinite ∧
      HasContinuousLogicalSubgroup C q (Arithmetic.criticalDepth q d) := by
  classical
  obtain ⟨p, W, hcard, hencoded, hself, hsq, hnonscalar⟩ :=
    stabilizer_exact_logicalPauli C hstabilizer hdistance
  have hpdist : 2 ≤ (pauliSupport p).card := by omega
  have hrational : ∀ r : ℕ,
      projectiveClass (rationalRotation W r) ∈
        logicalImage C q (Arithmetic.criticalDepth q d) := by
    intro r
    have hsynth := pauli_rationalRotation_synthesis q hq p hpdist r
    rw [hcard] at hsynth
    obtain ⟨c, hceval⟩ := hsynth
    refine ⟨c, rationalRotation W r, ?_, rfl⟩
    rw [hceval]
    exact implements_rationalRotation_subspace C _ W hencoded hself hsq r
  have hrotation : ∀ t : ℝ,
      projectiveClass (rotation W t) ∈ logicalImage C q (Arithmetic.criticalDepth q d) := by
    intro t
    have hsynth := pauli_rotation_synthesis q hq p hpdist t
    rw [hcard] at hsynth
    obtain ⟨c, hceval⟩ := hsynth
    refine ⟨c, rotation W t, ?_, rfl⟩
    rw [hceval]
    exact implements_rotation_subspace C _ W hencoded hself hsq t
  constructor
  · apply (rationalRotation_classes_infinite hnonscalar).mono
    rintro a ⟨r, rfl⟩
    exact hrational r
  · refine ⟨rotation W, continuous_rotation W, rotation_isUnitary hself hsq,
      rotation_zero W, rotation_add hsq, ?_, hrotation⟩
    exact ⟨Real.pi / 2, rotation_pi_div_two_not_projectivelyEquivalent_one hnonscalar⟩

theorem hInfinity_eq_of_finite_below_and_infinite_at
    (C : Code n dim ℓ g) (q H : ℕ)
    (hbelow : ∀ h : ℕ, h < H → (logicalImage C q h).Finite)
    (hat : (logicalImage C q H).Infinite) : hInfinity C q = (H : ℕ∞) := by
  unfold hInfinity
  apply le_antisymm
  · exact sInf_le ⟨H, rfl, hat⟩
  · apply le_sInf
    rintro r ⟨h, rfl, hinfinite⟩
    have hnat : H ≤ h := by
      by_contra hn
      have hlt : h < H := by omega
      exact hinfinite (hbelow h hlt)
    exact_mod_cast hnat

private theorem two_le_two_pow (k : ℕ) (hk : 1 ≤ k) : 2 ≤ 2 ^ k := by
  cases k with
  | zero => omega
  | succ k =>
      have hp : 0 < (2 : ℕ) ^ k := pow_pos (by decide) k
      rw [pow_succ]
      omega

private theorem sites_positive_of_actualDistance
    (C : Code n (fun _ => 2) (2 ^ k) 1) (hd : 2 ≤ d)
    (hdistance : HasActualDistance C d) : 1 ≤ n := by
  obtain ⟨p, hcard, _hnongauge⟩ := actualDistance_exists_nongauge_unphasedPauli C hdistance
  have hsites : (pauliSupport p).card ≤ n := by
    calc
      (pauliSupport p).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  omega

/-- Explicit conditional reduction: the sole remaining theorem premise is Theorem 1. -/
theorem theoremTwo_of_theoremOne (hT1 : theoremOne) : theoremTwo := by
  intro n k d q hk hd hq C hstabilizer hdistance
  obtain ⟨hinfinite, hcontinuous⟩ :=
    stabilizer_critical_logical_image C hk hd hq hstabilizer hdistance
  refine ⟨?_, hcontinuous⟩
  apply hInfinity_eq_of_finite_below_and_infinite_at C q (Arithmetic.criticalDepth q d) ?_ hinfinite
  intro h hh
  exact hT1 n (2 ^ k) 1 d (fun _ => 2)
    (sites_positive_of_actualDistance C hd hdistance) (two_le_two_pow k hk) (by decide) hd
    C hdistance.1 q h (Or.inl ⟨hq, hh⟩)

end CriticalDepth.Manuscript
end -- explicit closure of the original file-level noncomputable section
end Merged_TheoremTwoReduction

/- BudgetSemantics -/
section Merged_BudgetSemantics
/-!
# The original common total-depth budget

The manuscript counts all circuits of depth at most h. The set below is the
finite union of the arbitrary-gate-list images at depths 0 through h. No
monotonicity of exact-depth images, identity-layer padding, or generated-group
closure is assumed.
-/

noncomputable section

namespace CriticalDepth.Manuscript

variable {n ℓ g d k q h : ℕ} {dim : Fin n → ℕ}

def arbitraryLogicalImageAtMost (C : Code n dim ℓ g) (q h : ℕ) :
    Set (ProjectiveOperator (Fin ℓ)) :=
  {a | ∃ r : ℕ, r ≤ h ∧ a ∈ arbitraryLogicalImage C q r}

theorem arbitraryLogicalImageAtMost_eq_iUnion (C : Code n dim ℓ g) (q h : ℕ) :
    arbitraryLogicalImageAtMost C q h =
      ⋃ r : Fin (h + 1), arbitraryLogicalImage C q r.val := by
  ext a
  constructor
  · rintro ⟨r, hr, ha⟩
    exact Set.mem_iUnion.mpr ⟨⟨r, Nat.lt_succ_of_le hr⟩, ha⟩
  · intro ha
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp ha
    exact ⟨r.val, Nat.le_of_lt_succ r.isLt, hr⟩

theorem arbitraryLogicalImage_subset_atMost (C : Code n dim ℓ g)
    (q r h : ℕ) (hr : r ≤ h) :
    arbitraryLogicalImage C q r ⊆ arbitraryLogicalImageAtMost C q h := by
  intro a ha
  exact ⟨r, hr, ha⟩

theorem logicalImage_subset_atMost (C : Code n dim ℓ g) (q r h : ℕ) (hr : r ≤ h) :
    logicalImage C q r ⊆ arbitraryLogicalImageAtMost C q h := by
  intro a ha
  exact ⟨r, hr, logicalImage_subset_arbitraryLogicalImage C ha⟩

theorem arbitraryLogicalImageAtMost_mono (C : Code n dim ℓ g) (q : ℕ)
    {h h' : ℕ} (hh : h ≤ h') :
    arbitraryLogicalImageAtMost C q h ⊆ arbitraryLogicalImageAtMost C q h' := by
  rintro a ⟨r, hr, ha⟩
  exact ⟨r, hr.trans hh, ha⟩

theorem arbitraryLogicalImageAtMost_finite_of_exact (C : Code n dim ℓ g) (q h : ℕ)
    (hexact : ∀ r : ℕ, r ≤ h → (arbitraryLogicalImage C q r).Finite) :
    (arbitraryLogicalImageAtMost C q h).Finite := by
  rw [arbitraryLogicalImageAtMost_eq_iUnion]
  apply Set.finite_iUnion
  intro r
  exact hexact r.val (Nat.le_of_lt_succ r.isLt)

/-- The finite common-budget image follows from actual exact-depth finiteness. -/
theorem arbitraryLogicalImageAtMost_finite_of_theoremOne (hT1 : theoremOne)
    (C : Code n dim ℓ g) (hn : 1 ≤ n) (hℓ : 2 ≤ ℓ) (hg : 1 ≤ g) (hd : 2 ≤ d)
    (hdetect : DetectsBelow C d) (q h : ℕ)
    (hbudget : (2 ≤ q ∧ h < Arithmetic.criticalDepth q d) ∨ q = 1) :
    (arbitraryLogicalImageAtMost C q h).Finite := by
  apply arbitraryLogicalImageAtMost_finite_of_exact C q h
  intro r hr
  have hrbudget : (2 ≤ q ∧ r < Arithmetic.criticalDepth q d) ∨ q = 1 := by
    rcases hbudget with ⟨hq, hh⟩ | hq
    · exact Or.inl ⟨hq, hr.trans_lt hh⟩
    · exact Or.inr hq
  have hfinite := hT1 n ℓ g d dim hn hℓ hg hd C hdetect q r hrbudget
  exact arbitraryLogicalImage_finite_of_logicalImage_finite C hℓ hg hfinite

theorem arbitraryLogicalImageAtMost_not_dense (C : Code n dim ℓ g) (q h : ℕ)
    (hℓ : 2 ≤ ℓ) (hfinite : (arbitraryLogicalImageAtMost C q h).Finite) :
    ¬ Dense (projectiveUnitaryToOperator (Fin ℓ) ⁻¹' arbitraryLogicalImageAtMost C q h) :=
  finite_projectiveImage_not_dense_in_projectiveUnitary ℓ hℓ _ hfinite

/-- Source Theorem 1 with its original total-depth budget and non-density conclusion. -/
def theoremOneAtMost : Prop :=
  ∀ (n ℓ g d : ℕ) (dim : Fin n → ℕ), 1 ≤ n → 2 ≤ ℓ → 1 ≤ g → 2 ≤ d →
    ∀ C : Code n dim ℓ g, DetectsBelow C d → ∀ q h : ℕ,
      ((2 ≤ q ∧ h < Arithmetic.criticalDepth q d) ∨ q = 1) →
      (arbitraryLogicalImageAtMost C q h).Finite ∧
      ¬ Dense (projectiveUnitaryToOperator (Fin ℓ) ⁻¹' arbitraryLogicalImageAtMost C q h)

theorem theoremOneAtMost_of_theoremOne (hT1 : theoremOne) : theoremOneAtMost := by
  intro n ℓ g d dim hn hℓ hg hd C hdetect q h hbudget
  have hfinite := arbitraryLogicalImageAtMost_finite_of_theoremOne hT1 C
    hn hℓ hg hd hdetect q h hbudget
  exact ⟨hfinite, arbitraryLogicalImageAtMost_not_dense C q h hℓ hfinite⟩

def hInfinityAtMost (C : Code n dim ℓ g) (q : ℕ) : ℕ∞ :=
  sInf {r | ∃ h : ℕ, r = (h : ℕ∞) ∧ (arbitraryLogicalImageAtMost C q h).Infinite}

def HasContinuousLogicalSubgroupAtMost (C : Code n (fun _ => 2) ℓ 1) (q h : ℕ) : Prop :=
  ∃ W : ℝ → Operator (Fin ℓ), Continuous W ∧
    (∀ t, IsUnitary (W t)) ∧ W 0 = 1 ∧
    (∀ s t, W (s + t) = W s * W t) ∧
    (∃ t, ¬ ProjectivelyEquivalent (W t) 1) ∧
    (∀ t, projectiveClass (W t) ∈ arbitraryLogicalImageAtMost C q h)

theorem HasContinuousLogicalSubgroup.atMost (C : Code n (fun _ => 2) ℓ 1)
    (q h : ℕ) (hexact : HasContinuousLogicalSubgroup C q h) :
    HasContinuousLogicalSubgroupAtMost C q h := by
  obtain ⟨W, hcont, hunit, hzero, hadd, hnontriv, hmem⟩ := hexact
  refine ⟨W, hcont, hunit, hzero, hadd, hnontriv, ?_⟩
  intro t
  exact logicalImage_subset_atMost C q h h (le_refl _) (hmem t)

theorem hInfinityAtMost_eq_of_finite_below_and_infinite_at
    (C : Code n dim ℓ g) (q H : ℕ)
    (hbelow : ∀ h : ℕ, h < H → (arbitraryLogicalImageAtMost C q h).Finite)
    (hat : (arbitraryLogicalImageAtMost C q H).Infinite) :
    hInfinityAtMost C q = (H : ℕ∞) := by
  unfold hInfinityAtMost
  apply le_antisymm
  · exact sInf_le ⟨H, rfl, hat⟩
  · apply le_sInf
    rintro r ⟨h, rfl, hinfinite⟩
    have hnat : H ≤ h := by
      by_contra hn
      have hlt : h < H := by omega
      exact hinfinite (hbelow h hlt)
    exact_mod_cast hnat

private theorem budget_two_le_two_pow (k : ℕ) (hk : 1 ≤ k) : 2 ≤ 2 ^ k := by
  cases k with
  | zero => omega
  | succ k =>
      have hp : 0 < (2 : ℕ) ^ k := pow_pos (by decide) k
      rw [pow_succ]
      omega

private theorem budget_sites_positive (C : Code n dim ℓ g) (hd : 2 ≤ d)
    (hdistance : HasActualDistance C d) : 1 ≤ n := by
  obtain ⟨S, hS, _O, _hO, _hnon⟩ := hdistance.2
  have hsites : S.card ≤ n := by
    calc
      S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  omega

/-- Source Theorem 2 with the original at-most-depth definition of the critical depth. -/
def theoremTwoAtMost : Prop :=
  ∀ (n k d q : ℕ), 1 ≤ k → 2 ≤ d → 2 ≤ q →
    ∀ C : Code n (fun _ => 2) (2 ^ k) 1,
      IsStabilizer C → HasActualDistance C d →
        hInfinityAtMost C q = (Arithmetic.criticalDepth q d : ℕ∞) ∧
        HasContinuousLogicalSubgroupAtMost C q (Arithmetic.criticalDepth q d)

/-- Explicit conditional reduction; root must supply an actual Theorem 1 proof. -/
theorem theoremTwoAtMost_of_theoremOne (hT1 : theoremOne) : theoremTwoAtMost := by
  intro n k d q hk hd hq C hstabilizer hdistance
  obtain ⟨hinfinite, hcontinuous⟩ :=
    stabilizer_critical_logical_image C hk hd hq hstabilizer hdistance
  have hatmost : (arbitraryLogicalImageAtMost C q (Arithmetic.criticalDepth q d)).Infinite :=
    hinfinite.mono (logicalImage_subset_atMost C q (Arithmetic.criticalDepth q d)
      (Arithmetic.criticalDepth q d) (le_refl _))
  refine ⟨?_, HasContinuousLogicalSubgroup.atMost C q _ hcontinuous⟩
  apply hInfinityAtMost_eq_of_finite_below_and_infinite_at C q
    (Arithmetic.criticalDepth q d) ?_ hatmost
  intro h hh
  exact arbitraryLogicalImageAtMost_finite_of_theoremOne hT1 C
    (budget_sites_positive C hd hdistance) (budget_two_le_two_pow k hk) (by decide) hd
    hdistance.1 q h (Or.inl ⟨hq, hh⟩)

end CriticalDepth.Manuscript
end -- explicit closure of the original file-level noncomputable section
end Merged_BudgetSemantics

/- MainResults -/
section Merged_MainResults
/-!
# Closed manuscript targets

These declarations discharge the named reductions with the actual Theorem 1
proof. The at-most-depth targets also include the arbitrary finite gate-list
normalization and the common total-depth budget used in the manuscript.

This source file is a candidate until its recorded Lean build and recursive
axiom audit succeed; the declaration names alone are not verification evidence.
-/

namespace CriticalDepth.Manuscript

theorem theoremTwo_proved : theoremTwo :=
  theoremTwo_of_theoremOne theoremOne_proved

theorem theoremOneAtMost_proved : theoremOneAtMost :=
  theoremOneAtMost_of_theoremOne theoremOne_proved

theorem theoremTwoAtMost_proved : theoremTwoAtMost :=
  theoremTwoAtMost_of_theoremOne theoremOne_proved

end CriticalDepth.Manuscript
end Merged_MainResults
