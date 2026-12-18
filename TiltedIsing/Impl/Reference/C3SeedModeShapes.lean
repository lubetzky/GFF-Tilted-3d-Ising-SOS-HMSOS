-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedOrderedModes
public import TiltedIsing.Impl.Reference.C3WardEven
import all TiltedIsing.Impl.Reference.C3QuarticShellCarry
import Mathlib.Tactic

/-! # Finite connected mode shapes of the prepared C.3 action -/

public section

namespace TiltedIsing.Impl.Reference

open TwoBlock SiteCluster GMT20Parameters TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG
open scoped BigOperators

/-- The degree and ordered colours of a native incoming vertex. -/
abbrev Packet7C3SeedShape (m : ℕ) :=
  Σ k : {k : Fin (4*m+1) // Even k.val}, Fin k.val.val → Bool

/-- Forget the momenta of an incoming word while preserving each slot's
colour in the original exterior order. -/
def packet7C3SeedShape {m : ℕ} (S : Packet7C3SlowWords m) : Packet7C3SeedShape m :=
  let hcard := Finset.card_le_univ S.val
  ⟨⟨⟨S.val.card, by simpa using (Nat.lt_succ_of_le hcard)⟩, S.property.1⟩,
    genBlack ∘ packet7C3SplitWord S⟩

/-- The momentum assignments for one prescribed degree and colour word. -/
abbrev Packet7C3SeedAssignments {m : ℕ} (a : Packet7C3SeedShape m) :=
  {S : Packet7C3SlowWords m // packet7C3SeedShape S = a}

/-- Read an assignment's slot at the valence of its shape. -/
def packet7C3SeedLabel {m : ℕ} (a : Packet7C3SeedShape m)
    (S : Packet7C3SeedAssignments a) (i : Fin a.1.val.val) : Fin (2*m) :=
  packet7C3SplitWord S.val (Fin.cast (congrArg (fun a : Packet7C3SeedShape m =>
    a.1.val.val) S.property).symm i)

private theorem packet7C3SeedLabel_colour {m : ℕ} (a : Packet7C3SeedShape m)
    (S : Packet7C3SeedAssignments a) (i : Fin a.1.val.val) :
    genBlack (packet7C3SeedLabel a S i) = a.2 i := by
  obtain ⟨S, h⟩ := S
  subst a
  rfl

open Classical in
/-- The exact native split polynomial, with the sum over mode assignments
inside the sum over ordered word shapes. -/
theorem packet7C3_splitMode_eq_sum_shapes_of_even {m : ℕ} (V : Alg m)
    (hEven : ∀ S : Finset (Fin (4*m)), ¬ Even S.card → (basis m).coord S V = 0) :
    ExteriorAlgebra.map (splitModeGen m) V =
      ∑ a : Packet7C3SeedShape m, ∑ S : Packet7C3SeedAssignments a,
        (basis m).coord S.val.val V •
          ExteriorAlgebra.ιMulti ℂ a.1.val.val (fun i => Pi.single (packet7C3SeedLabel a S i) 1) := by
  rw [packet7C3_splitMode_eq_sum_orderedWords_of_even V hEven, ← Fintype.sum_sigma']
  apply Fintype.sum_equiv (Equiv.sigmaFiberEquiv packet7C3SeedShape).symm
  intro S
  rfl

/-- Every odd coordinate of the actual prepared shell vanishes on the
same absorbed history used by the two-labelled observables. -/
theorem packet7C3PreparedShell_coord_eq_zero_of_odd
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let z := P.scalarRatio (limitLocalValues c (V j))
    ∀ S : Finset (Fin (4*irDim c L)), ¬ Even S.card →
      (basis _).coord S (gmt20NativeShellInput P c L z (V j L)) = 0 := by
  intro P c V z S hS
  have h := (packet7C3WardEvenIncomings G g L 1 1 (fun _ => 0) (fun _ => 0) j S hS).1
  unfold gmt20NativeShellInput
  rw [quarticShell_coord_rescaleEven]
  change _ * (basis _).repr _ S = 0
  rw [h, mul_zero]

open Classical in
/-- At a fixed period, each positive connected log order on the actual
absorbed history is a finite sum over ordered degree and colour words,
balanced contraction choices, and mode assignments. The leaf weights
are the coordinates of the kinetically subtracted and field-rescaled
action. The exterior output still carries its unmodified slot order. -/
theorem packet7C3PreparedShell_logCoefficient_eq_modeShapeSum
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j r : ℕ) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let z := P.scalarRatio (limitLocalValues c (V j))
    let m := irDim c L
    let W := gmt20NativeShellInput P c L z (V j L)
    let C := P.shellCovariance c L j z
    stepLogCoefficient C (substitute W) (r+1) =
      embedSplitModes m (∑ a : Fin (r+1) → Packet7C3SeedShape m,
        let n := ∑ i, (a i).1.val.val
        let f := orderedModeOccurrenceFamily (fun i => (a i).1.val.val)
        let owner := (finSigmaFinEquiv (n := fun i => (a i).1.val.val)).symm
        let colour (k : Fin n) := (a (owner k).1).2 (owner k).2
        ∑ E : BalancedWickChoice colour, ∑ S : (i : Fin (r+1)) → Packet7C3SeedAssignments (a i),
          let label (k : Fin n) := packet7C3SeedLabel (a (owner k).1) (S (owner k).1) (owner k).2
          (((r+1).factorial : ℂ)⁻¹ * ∏ i, (basis m).coord (S i).val.val W) •
            balancedWickGraphPolynomial (Matrix.diagonal C) f E
              (genSite ∘ label) (genSite ∘ label) (fun k => Pi.single (label k) 1)) := by
  intro P c V z m W C
  rw [packet7C3_stepLogCoefficient_eq_diagonalSite,
    packet7C3_splitMode_eq_sum_shapes_of_even W (packet7C3PreparedShell_coord_eq_zero_of_odd G g L j)]
  exact congrArg (embedSplitModes m)
    (siteMixedLogCoefficient_diagonal_eq_shapeSum_of_orderedModes (r := r) C
      (A := fun _ => Packet7C3SeedShape m) (M := fun _ a => Packet7C3SeedAssignments a)
      (fun _ a => a.1.val.val) (fun _ a => a.2) (fun _ _ S => (basis m).coord S.val.val W)
      (fun _ => packet7C3SeedLabel) (fun _ a => a.1.property) (fun _ => packet7C3SeedLabel_colour))

end TiltedIsing.Impl.Reference
