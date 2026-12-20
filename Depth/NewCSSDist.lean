module

public import Depth.NewCSSCounts

@[expose] public section
noncomputable section
namespace CriticalDepth.Manuscript20261114.CSSCheckSpaces
open CriticalDepth.Manuscript20261114.CSSCode
open Matrix
open scoped BigOperators Matrix
local notation "𝔽" => ZMod 2
variable {n a b : ℕ}
set_option maxHeartbeats 2400000


variable {R E : ℕ}

theorem plantX_count (g : Scale n a b R E)
    (p : BW n) (hp : p ≠ 0) :
    Nat.card {G : Fin a → PlantedColumnSpace p //
      badXCheckSample p (R+1) (R * (a + 1)) G} * 2 ^ 4 ≤
        Nat.card (Fin a → PlantedColumnSpace p) := by
  let d := R+1
  let w := R * (a + 1)
  let k := E * (w + 1)
  let : Fintype (PlantedColumnSpace p) := Fintype.ofFinite _
  let N := Fintype.card (PlantedColumnSpace p)
  have hN : N = 2 ^ (n - 1) := by
    rw [show N = Nat.card (PlantedColumnSpace p) from Nat.card_eq_fintype_card.symm]
    exact card_planted_columnSpace p hp
  have ha := g.x
  have hn := g.low
  have hw : w+1 ≤ n := (Nat.succ_le_succ (le_max_left _ _)).trans g.shell
  have hcD : natShells n d ≤ 2 ^ (a-5) :=
    (natShells_le_power n d E (by omega) g.card (hn.trans g.card)).trans
      (Nat.pow_le_pow_right (by decide) (by have := g.dualX; change E*(R+2) ≤ a-5; omega))
  have hcard := card_bad_xChecks_le (a := a) (d := d) (w := w) p
  rw [Nat.card_eq_fintype_card (α := (Fin a → PlantedColumnSpace p)),
    Fintype.card_fun, Fintype.card_fin]
  exact (Nat.mul_le_mul_right _ hcard).trans
    (binaryCheck_distance_bad_scaled a k 4 (natShells n w) (natShells n d) (by omega) (natShells_le_power n w E (by omega) g.card (hw.trans g.card)) hcD
      (by omega) N (hN ▸ Nat.pow_le_pow_right (by decide) g.primalX))

theorem plantZ_count (g : Scale n a b R E)
    (H : Submodule CSSBit (BW n)) (hH : Module.finrank CSSBit H = a)
    (hDist : ∀ x ∈ H, x ≠ 0 → R * (a + 1) < wordWeight x) :
    Nat.card {D : Fin b → cssOrthogonal H //
      badZCheckSample H (newCut a b R) (R * (a + 1)) D} * 2 ^ 4 ≤
        Nat.card (Fin b → cssOrthogonal H) := by
  let T := newCut a b R
  let W := R * (a + 1)
  let k := E * (T + 1)
  let : Fintype (cssOrthogonal H) := Fintype.ofFinite _
  let N := Fintype.card (cssOrthogonal H)
  have hN : N = 2 ^ (n - a) := by
    dsimp [N]
    rw [Module.card_eq_pow_finrank (K := CSSBit), ZMod.card, cssOrthogonal_finrank, hH]
  have hb := g.z
  have hn := g.low
  have hw : W+1 ≤ n := (Nat.succ_le_succ (le_max_left _ _)).trans g.shell
  have hcW : natShells n W ≤ 2 ^ (b-5) :=
    (natShells_le_power n W E (by omega) g.card (hw.trans g.card)).trans
      (Nat.pow_le_pow_right (by decide) (by have := g.dualZ; dsimp [W]; omega))
  have hcard := card_bad_zChecks_le H b T W hDist
  rw [Nat.card_eq_fintype_card (α := (Fin b → cssOrthogonal H)),
    Fintype.card_fun, Fintype.card_fin]
  exact (Nat.mul_le_mul_right _ hcard).trans
    (binaryCheck_distance_bad_scaled b k 4 (natShells n T) (natShells n W) (by omega) (natShells_le_power n T E (by omega) g.card (g.shell.trans g.card)) hcW
      (by omega) N (hN ▸ Nat.pow_le_pow_right (by decide) g.primalZ))

end CriticalDepth.Manuscript20261114.CSSCheckSpaces
