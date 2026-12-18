-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalLocality
public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeTarget
import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalSeparation

/-! # Geometric annealed locality for encoded interface windows -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal InterfaceDiscreteMeasurable

/--
Statement (Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]).
For a fixed observation set and a fixed radius at least 25, put its black
triangles in the quotient of the radius-half ball. For eventually compact
positive winding slopes, the image-law average of the geometric TV between
the complete and the restricted observations is bounded by the two source
exponentials times the cardinality of the original site set. The same
physical radius is used in the restricted measure. The conditional input is
the actual rooted interacting witness tail.
-/
theorem interfaceJointWindow_geometricAnnealed_le_of_actualWitnessTail {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (htail : InterfaceActualInteractingWitnessTailStatement) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
      ∀ β ≥ β₀, ∀ (Θ : ℕ+ → ℕ+ × ℕ+),
        (∀ᶠ n : ℕ in atTop,
          ((((Θ n.succPNat).1 : ℕ) : ℝ) / (n.succPNat : ℕ),
           (((Θ n.succPNat).2 : ℕ) : ℝ) / (n.succPNat : ℕ)) ∈ K) →
        ∀ (A : Finset (ℤ × ℤ)) (r : ℕ), 25 ≤ r → interfaceKernelLawGood A r →
          ∀ᶠ n : ℕ in atTop, ∃ hn : 3 ≤ (n.succPNat : ℕ),
            let m := n.succPNat
            let T := A.image (fun x =>
              quotientHex (diagonalLattice m (Θ m).1 (Θ m).2) (blackVertex x))
            let o := flatTorusProjection m (Θ m).1 (Θ m).2 0
            interfaceImageExpectationENN U β hn (fun M =>
              interfaceEventTV
                (interfaceCompleteMeasure U β hn M (interfaceWitnessEnlargement U β M) T)
                (interfaceRestrictedMeasure U β hn M (interfaceWitnessEnlargement U β M) o r T)) ≤
              ENNReal.ofReal (C * A.card * (Real.exp (-c * Real.rpow β (3 / 10) * r) +
                Real.exp (-c * historyRadius β * r))) := by
  obtain ⟨C, c, cw, cs, β₀, hC, hc, _, hcs, hβ₀, hloc⟩ :=
    interfaceConditionalLocality_of_actualWitnessTail htail U K hK
  refine ⟨C, c, β₀, hC, hc, hβ₀, fun β hβ Θ hΘ A r hr hg => ?_⟩
  obtain ⟨N, hN⟩ := hloc β hβ
  obtain ⟨L, hL⟩ := exists_nat_ge ((r : ℝ) / cs)
  filter_upwards [hΘ, eventually_ge_atTop (max 3 (max N L))] with n hslopes hn
  let m := n.succPNat
  have hn3 : 3 ≤ (m : ℕ) := le_trans ((le_max_left 3 _).trans hn) (Nat.le_succ _)
  have hnN : N ≤ (m : ℕ) :=
    le_trans (((le_max_left N L).trans (le_max_right 3 _)).trans hn) (Nat.le_succ _)
  have hnL : (L : ℝ) ≤ (m : ℕ) := by
    exact_mod_cast (show L ≤ (m : ℕ) from
      le_trans (((le_max_right N L).trans (le_max_right 3 _)).trans hn) (Nat.le_succ _))
  have hrn : (r : ℝ) ≤ cs * (m : ℕ) := by
    simpa only [mul_comm] using (div_le_iff₀ hcs).mp (hL.trans hnL)
  refine ⟨hn3, ?_⟩
  let tri (x : ℤ × ℤ) := quotientHex (diagonalLattice m (Θ m).1 (Θ m).2) (blackVertex x)
  have hbound := (hN m (Θ m).1 (Θ m).2 hnN hslopes hn3 r hrn (A.image tri)).2.2.1 _
    (interfaceJointWindow_subset_halfBall m (Θ m).1 (Θ m).2 A r hr hg)
  refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcard : ((A.image tri).card : ℝ) ≤ A.card := by
    exact_mod_cast Finset.card_image_le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hC.le) (by positivity)

end TiltedIsing.Impl.Transfer
