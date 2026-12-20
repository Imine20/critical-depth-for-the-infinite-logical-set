module

public import Depth.OneQubitBareSynthesis

@[expose] public section
noncomputable section

set_option maxHeartbeats 2000000

namespace CriticalDepth.Delayed

open Matrix Manuscript ReviewV2 Arithmetic
open scoped BigOperators Kronecker ENat

/-!
# The two marker sectors

A marker projector is diagonal in the computational basis. An operator
supported on the marker sites and preserving a fixed marker string is
scalar on the part of the string sector that it preserves.
-/

abbrev Logical := Fin 2 × Fin 1
abbrev Enc (n : ℕ) := Matrix (QubitBasis n) Logical ℂ

def a : ℂ := (Real.sqrt 3 : ℂ) / 2
def b : ℂ := 1 / 2

theorem a_star : star a = a := by simp [a]
theorem b_star : star b = b := by simp [b]
theorem a_sq : a * a = 3 / 4 := by
  have hr : (Real.sqrt 3 : ℂ) ^ 2 = (3 : ℂ) := by
    exact_mod_cast (Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num))
  unfold a
  linear_combination hr / 4
theorem b_sq : b * b = 1 / 4 := by norm_num [b]
theorem a_ne : a ≠ 0 := by
  intro he
  have := a_sq
  rw [he] at this
  norm_num at this
theorem b_ne : b ≠ 0 := by norm_num [b]

variable {n : ℕ}

def mix (A B : Enc n) : Enc n := a • A + b • B

def marker (i : Fin n) : Operator (QubitBasis n) :=
  diagonal fun x => if x i = 0 then 1 else 0

theorem marker_mul (i : Fin n) (A : Enc n) (x : QubitBasis n) (l : Logical) :
    (marker i * A) x l = (if x i = 0 then 1 else 0 : ℂ) * A x l :=
  diagonal_mul _ _ _ _

theorem marker_supported (i : Fin n) : SupportedOn (marker i) {i} := by
  classical
  let S : Finset (Fin n) := {i}
  let t : S := ⟨i,by simp [S]⟩
  refine ⟨diagonal (fun x : LocalBasis (fun _ => 2) S => if x t = 0 then 1 else 0), ?_⟩
  ext x y
  by_cases h : x = y
  · subst y
    simp [marker,localEmbed,S,t]
  · rw [marker,diagonal_apply_ne _ h]
    unfold localEmbed
    split
    · rename_i hoff
      symm
      apply diagonal_apply_ne
      intro he
      apply h
      funext j
      by_cases hj : j ∈ ({i} : Finset (Fin n))
      · exact congrFun he ⟨j,hj⟩
      · exact hoff j hj
    · rfl

theorem marker_idem (i : Fin n) : marker i * marker i = marker i := by
  ext x y
  simp only [marker,diagonal_mul,diagonal_apply]
  split_ifs <;> simp

theorem marker_star (i : Fin n) : (marker i).conjTranspose = marker i := by
  simp [marker,diagonal_conjTranspose,apply_ite star]

def Sector (T : Finset (Fin n)) (s : Fin 2) (A : Enc n) : Prop :=
  ∀ x l, A x l ≠ 0 → ∀ i ∈ T, x i = s

variable {T : Finset (Fin n)} {A B : Enc n}

theorem Sector.left (hA : Sector T 0 A) (i : Fin n) (hi : i ∈ T) : marker i * A = A := by
  ext x l
  by_cases h : A x l = 0
  · simp [marker_mul,h]
  · simp [marker_mul,hA x l h i hi]

theorem Sector.right (hB : Sector T 1 B) (i : Fin n) (hi : i ∈ T) : marker i * B = 0 := by
  ext x l
  by_cases h : B x l = 0
  · simp [marker_mul,h]
  · simp [marker_mul,hB x l h i hi]

theorem Sector.of_left (h : ∀ i ∈ T, marker i * A = A) : Sector T 0 A := by
  intro x l hx i hi
  by_contra hn
  have := congrArg (fun (M : Enc n) => M x l) (h i hi)
  simp [marker_mul,hn] at this
  exact hx this.symm

theorem Sector.of_right (h : ∀ i ∈ T, marker i * B = 0) : Sector T 1 B := by
  intro x l hx i hi
  by_contra hn
  have h0 : x i = 0 := (show ∀ m : Fin 2, m ≠ 1 → m = 0 by decide) (x i) hn
  have := congrArg (fun (M : Enc n) => M x l) (h i hi)
  simp [marker_mul,h0,hx] at this

theorem Sector.cross (hA : Sector T 0 A) (hB : Sector T 1 B)
    (P : Operator (QubitBasis n)) {S : Finset (Fin n)} (hs : SupportedOn P S)
    (hlt : S.card < T.card) : A.conjTranspose * P * B = 0 := by
  obtain ⟨i,hi,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hc := ((marker_supported i).commute hs (by simpa using hn)).eq
  have ha : A.conjTranspose * marker i = A.conjTranspose := by
    simpa only [conjTranspose_mul,marker_star] using congrArg conjTranspose (hA.left i hi)
  calc
    _ = A.conjTranspose * marker i * P * B := by rw [ha]
    _ = A.conjTranspose * P * (marker i * B) := by rw [Matrix.mul_assoc A.conjTranspose, hc, ← Matrix.mul_assoc, Matrix.mul_assoc (A.conjTranspose * P)]
    _ = 0 := by rw [hB.right i hi,Matrix.mul_zero]

theorem Sector.orth (hA : Sector T 0 A) (hB : Sector T 1 B)
    (ht : T.Nonempty) : A.conjTranspose * B = 0 := by
  obtain ⟨i,hi⟩ := ht
  have ha : A.conjTranspose * marker i = A.conjTranspose := by
    simpa only [conjTranspose_mul,marker_star] using congrArg conjTranspose (hA.left i hi)
  calc
    _ = A.conjTranspose * marker i * B := by rw [ha]
    _ = 0 := by rw [Matrix.mul_assoc,hB.right i hi,Matrix.mul_zero]

theorem Sector.scalar {s : Fin 2} (hA : Sector T s A)
    {D : Operator (QubitBasis n)} (hD : SupportedOn D T) (he : Sector T s (D * A)) :
    ∃ z : ℂ, D * A = z • A := by
  classical
  obtain ⟨O,rfl⟩ := hD
  refine ⟨O (fun _ => s) (fun _ => s), ?_⟩
  ext x l
  by_cases hx : ∀ i ∈ T, x i = s
  · have ex : (fun i : T => x i.val) = fun _ => s := funext fun i => hx _ i.property
    rw [Matrix.mul_apply, Finset.sum_eq_single x]
    · simp [localEmbed, ex]
    · intro y _ hy
      by_cases hy' : A y l = 0
      · simp [hy']
      have hxy : ¬ ∀ i, i ∉ T → x i = y i := by
        intro h
        apply hy
        funext i
        by_cases hi : i ∈ T
        · exact (hA y l hy' i hi).trans (hx i hi).symm
        · exact (h i hi).symm
      simp [localEmbed, hxy]
    · simp
  · have ha : A x l = 0 := by_contra fun h => hx (hA x l h)
    have hd : (localEmbed T O * A) x l = 0 := by_contra fun h => hx (he x l h)
    simp [ha,hd]

end CriticalDepth.Delayed
