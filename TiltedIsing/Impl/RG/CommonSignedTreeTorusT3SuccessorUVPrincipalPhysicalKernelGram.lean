-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalMatchedKernelReadback

/-! # The full physical covariance Gram on an original patch carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Lozenge
open scoped InnerProductSpace ComplexInnerProductSpace

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- On any original patch occurrence maps, add a section correction Gram
to the actual gauged matched family covariance. The result keeps the
physical torus site gauges and has no dependence on the carrier size. -/
theorem uvPrincipalPhysicalKernelGram_of_sectionGram
    {T : RGTorusShape} {ι : Type*} {C : FirstStepFamilyGramConstants}
    (D : FirstStepFamilyCovariance ι C) (member : ι)
    (y : Fin 3 → ℂ) (o : Q[T] → HexCoord) {n : ℕ}
    (loc : HexVertex → Fin n) (s : Fin n → ℤ × ℤ)
    (hs : ∀ q : Q[T], ∀ b : Bool,
      s (loc (o q,b)) = torusFirstStepModeCoordinates (o q))
    {m : ℕ} (x z : Fin m → Fin (Fintype.card Q[T]))
    (correction : Matrix (Fin m) (Fin m) ℂ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U V : Fin m → H) {a u v : ℝ} (ha : 0 < a)
    (hcorrection : ∀ i j, correction i j = inner ℂ (U i) (V j))
    (hU : ∀ i, ‖U i‖ ≤ u) (hV : ∀ j, ‖V j‖ ≤ v)
    :
    let fast : Matrix (Fin n) (Fin n) ℂ := fun i j => D.kernel member (s i-s j)
    let base : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      physicalT3MatchedSiteCovariance y o loc fast (x i) (z j)
    ∃ F G : Fin m → WithLp 2 (CorrectGramSpace × H),
      (∀ i j, (base+correction) i j = inner ℂ (F i) (G j)) ∧
      (∀ i, ‖F i‖ ≤ C.ordinaryMass/a + u) ∧
      (∀ j, ‖G j‖ ≤ Real.sqrt (1+a^2) + v) := by
  intro fast base
  let xMode (i : Fin m) :=
    torusFirstStepModeCoordinates (o (rgBerezinCoordinateIndex T (x i)))
  let zMode (j : Fin m) :=
    torusFirstStepModeCoordinates (o (rgBerezinCoordinateIndex T (z j)))
  let phaseLeft (i : Fin m) :=
    torusFirstTreesWhiteSiteGauge y (o (rgBerezinCoordinateIndex T (x i)))
  let phaseRight (j : Fin m) :=
    torusFirstTreesBlackSiteGauge y (o (rgBerezinCoordinateIndex T (z j)))
  have hmode : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  have hphaseLeft : ∀ i, ‖phaseLeft i‖ ≤ 1 := by
    intro i
    simp [phaseLeft, torusFirstTreesWhiteSiteGauge, torusFirstStepOrientationCharacter_norm]
  have hphaseRight : ∀ j, ‖phaseRight j‖ ≤ 1 := by
    intro j
    simp [phaseRight, torusFirstTreesBlackSiteGauge, torusFirstStepOrientationCharacter_norm, hmode]
  have hbase : ∀ i j, base i j =
      phaseLeft i * D.kernel member (xMode i-zMode j) * phaseRight j := by
    intro i j
    simpa only [base, phaseLeft, phaseRight, xMode, zMode, Matrix.of_apply] using
      (uvPrincipalMatchedSiteCovariance_eq_familyKernel D member y o loc s hs
        (x i) (z j))
  obtain ⟨F,G,hgram,hF,hG⟩ :=
    uvPrincipalKernel_addSectionGram D member ha xMode zMode phaseLeft phaseRight
      base correction U V hbase hcorrection hphaseLeft hphaseRight hU hV
  exact ⟨F,G,hgram,hF,hG⟩

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

