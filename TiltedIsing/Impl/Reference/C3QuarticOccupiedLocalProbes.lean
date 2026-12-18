-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedKineticReadout
public import TiltedIsing.Impl.Reference.C3QuarticRetainedProbe
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteBridge
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import all TiltedIsing.Impl.Reference.C3QuarticRestorePhase
import Mathlib.Tactic

/-! # Local readouts of the surviving wedge in an occupied C.3 row -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock SiteCluster

private theorem retainedProbe_slow_projection (c L T : ℝ) (a : ℂ)
    (β : Bool × Bool) (x : ℝ × ℝ) :
    phiEmbedGen (phiGen (shiftGen (packet7C3RetainedPositionProbe c L T a β x))) =
      packet7C3RetainedPositionProbe c L T a β x := by
  have h (i : Fin (irDim c L)) (p : Bool) :
      phiGen (shiftGen (Pi.single (phiIdx i p) 1)) = phiGen (Pi.single (phiIdx i p) 1) :=
    congrArg Prod.snd (split_shift_phiIdx i p)
  unfold packet7C3RetainedPositionProbe
  simp only [map_sum, map_smul, h, phiEmbedGen_phiGen_phiIdx]

/-- The slow exterior coordinate in the BBF row is the original retained
Fourier coordinate after its slow inclusion. -/
theorem packet7C3OccupiedSlowWedge_coord {t : ℕ}
    (c L T : ℝ) (a : ℂ) (β : Fin t → Bool × Bool) (x : Fin t → ℝ × ℝ)
    (U : Finset (Fin (2*irDim c L))) :
    let v i := packet7C3RetainedPositionProbe c L T a (β i) (x i)
    (monomialBasis _).coord U
        (ExteriorAlgebra.ιMulti ℂ t (fun i => phiGen (shiftGen (v i)))) =
      (basis _).coord (U.map (phiEmb _)) (ExteriorAlgebra.ιMulti ℂ t v) := by
  intro v
  rw [← coord_phiEmbed, phiEmbed, ExteriorAlgebra.map_apply_ιMulti]
  congr 2
  funext i
  exact retainedProbe_slow_projection c L T a (β i) (x i)

/-- Taking out four inverse Fourier areas gives the signed quartic test
on the actual surviving coordinates of the BBF row. -/
theorem packet7C3OccupiedSlowWedge_quadSet
    (c L T : ℝ) (hT : 0 < T) (a : ℂ) (n : ℤ × ℤ) (hn : n ∈ irModes c L)
    (β : Fin 4 → Bool × Bool) (x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) :
    let A := irEquiv c L (⟨n, hn⟩, 1)
    let B := irEquiv c L (⟨n, hn⟩, -1)
    let E i := phiGen (shiftGen (packet7C3RetainedPositionProbe c L T a (β i) (x (.inl i))))
    ((T : ℂ)^2)^4 * (monomialBasis _).coord (quadSet A B) (ExteriorAlgebra.ιMulti ℂ 4 E) =
      a⁻¹^4 * (packet7C3QuarticLabelSign c L n hn β *
        packet7C3QuarticFourierPhase T n (fun i => (β i).2) x) := by
  intro A B E
  change ((T : ℂ)^2)^4 * (monomialBasis _).coord (quadSet A B)
    (ExteriorAlgebra.ιMulti ℂ 4 (fun i => phiGen (shiftGen
      (packet7C3RetainedPositionProbe c L T a (β i) (x (.inl i)))))) = _
  rw [packet7C3OccupiedSlowWedge_coord, show (quadSet A B).map (phiEmb _) =
    packet7C3QuarticSupport c L n hn from quadSet_map A B,
    packet7C3RetainedPositionProbe_quartic]
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  field_simp

/-- The signed pair probe used in the kinetic limit is exactly the
area-normalized surviving pair coordinate in the occupied row. -/
theorem packet7C3OccupiedSlowWedge_pairSet
    (c L T : ℝ) (a : ℂ) (n : ℤ × ℤ) (hn : n ∈ irModes c L)
    (β : Fin 2 → Bool × Bool) (x : Fin 2 → ℝ × ℝ) :
    let A := irEquiv c L (⟨n, hn⟩, (1 : ℤˣ))
    let E i := phiGen (shiftGen (packet7C3RetainedPositionProbe c L T a (β i) (x i)))
    (-((T : ℂ)^4)) * (monomialBasis _).coord (pairSet A) (ExteriorAlgebra.ιMulti ℂ 2 E) =
      packet7C3OccupiedPairProbe c L T a (β 0) (β 1) (x 0) (x 1) n := by
  intro A E
  change (-((T : ℂ)^4)) * (monomialBasis _).coord (pairSet A)
    (ExteriorAlgebra.ιMulti ℂ 2 (fun i => phiGen (shiftGen
      (packet7C3RetainedPositionProbe c L T a (β i) (x i))))) = _
  rw [packet7C3OccupiedSlowWedge_coord, pairSet_map, packet7C3OccupiedPairProbe, dite_eq_left hn]
  simp only [A, ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  rfl

/-- The quartic amplitude is independent of the volume once the four
Fourier areas have been accounted for. Its remaining phase has modulus one. -/
theorem packet7C3OccupiedQuarticPhase_norm
    (T : ℝ) (n : ℤ × ℤ) (ε : Fin 4 → Bool) (x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) :
    ‖packet7C3QuarticFourierPhase T n ε x‖ = 1 := by
  rw [packet7C3QuarticFourierPhase, norm_prod]
  simp only [referenceDensityTorusRawFourierPhase, neg_mul, Complex.norm_exp, Complex.neg_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_self, neg_zero, Real.exp_zero, Finset.prod_const_one]

/-- At a fixed label and fixed incoming positions the quartic phase
converges to one in the plane limit. -/
theorem packet7C3OccupiedQuarticPhase_tendsto
    (n : ℤ × ℤ) (ε : Fin 4 → Bool) (x : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) :
    Tendsto (fun T : ℝ => packet7C3QuarticFourierPhase T n ε x) atTop (𝓝 1) := by
  have h (i : Fin 4) : Tendsto (fun T : ℝ => Complex.exp (referenceDensityTorusRawFourierPhase T n
      (if ε i then x (.inl i) else -x (.inl i)))) atTop (𝓝 1) :=
    packet7C3OccupiedSlowPhase_tendsto_one n tendsto_const_nhds
  simpa only [packet7C3QuarticFourierPhase, Finset.prod_const_one] using
    tendsto_finsetProd Finset.univ (fun i _ => h i)

end TiltedIsing.Impl.Reference
