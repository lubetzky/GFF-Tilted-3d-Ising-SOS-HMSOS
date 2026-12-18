-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeCandidate
public import TiltedIsing.Impl.RG.ReferenceTwoEdgeNormalization
import Mathlib.Tactic

/-! # Finite torus dictionary for the GMT20 two-point candidates -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- The cutoff data use the same connected derivative of (4.15) as the
finite torus. The covariance has the factor L²/(Z√Δ) from (4.6);
each position field carries L⁻² and the physical phase from (4.7).
These conventions are implemented by the native Ward insertions. -/
@[expose] noncomputable def referenceTwoEdgeCutoffs (P : GMT20WardTorusParameters) :
    GMT20TwoPointCutoffs where
  partition L N := gmt20WardInsertion P L.val (zero_lt_one.trans_le L.property) N 1
  connected L N := referenceTwoEdgeCovariance P L.val (zero_lt_one.trans_le L.property) N

/-- The wrapped partition domain and the two cutoff filters agree with
the concrete torus prescription. -/
theorem referenceTwoEdgeCutoffs_hasLimit_iff (P : GMT20WardTorusParameters)
    (mass ω ω' : Bool) (x : ℝ × ℝ) (S : ℂ) :
    (referenceTwoEdgeCutoffs P).HasLimit mass ω ω' x S ↔
      ReferenceTwoEdgeCutoffLimit P mass ω ω' x S := by
  constructor
  · rintro ⟨U, hU, hLim⟩
    refine ⟨U, ?_, hLim⟩
    filter_upwards [hU] with L hL
    exact ⟨zero_lt_one.trans_le L.property, hL⟩
  · rintro ⟨U, hU, hLim⟩
    refine ⟨U, ?_, hLim⟩
    filter_upwards [hU] with L hL
    obtain ⟨_, h⟩ := hL
    exact h

/-- The rotated physical coordinate in (4.17) has no other zero.
The inverse momentum chart is linear and injective, and the real
and imaginary components of the adapted Dirac symbol are independent. -/
theorem referenceTwoEdgePhi_ne_zero (P : GMT20WardTorusParameters) (ω : Bool)
    (x : ℝ × ℝ) (hx : x ≠ 0) : referenceTwoEdgePhi P ω x ≠ 0 := by
  intro he
  let K := P.momentumChart.symm
  let a := K (1, 0)
  let b := K (0, 1)
  have hΔ : 0 < Real.sqrt P.discriminant.val := Real.sqrt_pos.mpr P.discriminant.property
  have hEq : K (-x.2, x.1) = -x.2 • a + x.1 • b := by
    have hv : (-x.2, x.1) =
        -x.2 • ((1, 0) : ℝ × ℝ) + x.1 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp [smul_eq_mul]
    rw [hv, map_add, map_smul, map_smul]
  have hDir : referenceTwoEdgePhysicalDispersion P ω (0, 1) * (x.1 : ℂ) -
      referenceTwoEdgePhysicalDispersion P ω (1, 0) * (x.2 : ℂ) = 0 := by
    exact (mul_eq_zero.mp he).resolve_left (by cases ω <;> norm_num)
  have hRe := congrArg Complex.re hDir
  have hIm := congrArg Complex.im hDir
  have hComp₁ : -x.2 * a.1 + x.1 * b.1 = 0 := by
    have hz : Real.sqrt P.discriminant.val * (-x.2 * a.1 + x.1 * b.1) = 0 := by
      cases ω <;>
        simp [referenceTwoEdgePhysicalDispersion, referenceDensityDiracDispersion,
          Complex.mul_re, Complex.mul_im] at hIm <;>
        dsimp only [a, b, K] <;> linear_combination -hIm
    exact (mul_eq_zero.mp hz).resolve_left hΔ.ne'
  have hComp₂ : -x.2 * a.2 + x.1 * b.2 = 0 := by
    have hz : Real.sqrt P.discriminant.val * (-x.2 * a.2 + x.1 * b.2) = 0 := by
      cases ω <;>
        simp [referenceTwoEdgePhysicalDispersion, referenceDensityDiracDispersion,
          Complex.mul_re, Complex.mul_im] at hRe <;> dsimp only [a, b, K]
      · linear_combination -hRe
      · linear_combination hRe
    exact (mul_eq_zero.mp hz).resolve_left hΔ.ne'
  have hZero : K (-x.2, x.1) = K 0 := by
    rw [hEq, map_zero]
    exact Prod.ext (by simpa [smul_eq_mul] using hComp₁) (by simpa [smul_eq_mul] using hComp₂)
  have h := K.injective hZero
  exact hx (Prod.ext (congrArg Prod.snd h) (by simpa using congrArg Prod.fst h))

/-- The physical dispersion chart and the bare factors of (4.17)–(4.20). -/
@[expose] noncomputable def referenceTwoEdgeChart (P : GMT20WardTorusParameters)
    : GMT20TwoPointChart where
  Z := P.wavefunction
  Δ := P.discriminant
  phi := referenceTwoEdgePhi P
  phi_ne_zero := referenceTwoEdgePhi_ne_zero P

/-- In the fixed-chart family of (4.19), varying the bare quartic
changes the interaction only. In particular the coordinate in (4.17)
is unchanged. -/
theorem referenceTwoEdgeChart_updateQuartic (P : GMT20WardTorusParameters) (g : ℝ) :
    referenceTwoEdgeChart { P with bareQuartic := g } = referenceTwoEdgeChart P :=
  rfl

/-- The analytic family supplies its asymptotics for the actual model
with its quartic replaced by g and its covariance chart held fixed. -/
theorem referenceTwoEdgeFamily_specialize_of_GMT20 (P : GMT20WardTorusParameters)
    (h : GMT20ReferenceTwoEdgeFamilyCandidate (referenceTwoEdgeChart P)
      (fun g => referenceTwoEdgeCutoffs { P with bareQuartic := g })) :
    ∃ ε > (0 : ℝ), ∃ B : ℝ → ℂ, AnalyticAt ℝ B 0 ∧ B 0 = 1 ∧
      ∀ g : ℝ, |g| < ε →
        let P' := { P with bareQuartic := g }
        ∃ hτ : |gmt20ReferenceTau (referenceTwoEdgeChart P').Δ.val g| < 1,
          GMT20ReferenceTwoEdgeAsymptoticsCandidate (referenceTwoEdgeChart P')
            (referenceTwoEdgeCutoffs P') g (B g) hτ := by
  obtain ⟨ε, hε, B, hAnalytic, h0, hValues⟩ := h
  exact ⟨ε, hε, B, hAnalytic, h0, hValues⟩

end TiltedIsing.Impl.RG
