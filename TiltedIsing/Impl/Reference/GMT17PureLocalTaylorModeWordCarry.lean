-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeVertices
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeProjection
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRestart
import TiltedIsing.Impl.Reference.GMT17PureLocalDerivativeExponent
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase

/-! # Carrying the signed words to the next mode shell

The scalar subtraction drops the zero-valence graph terms. Field
normalization multiplies each remaining term by a function of its
valence and leaves the order of its external slots intact. The
quadratic and quartic subtractions are the separate local vertices
in the fixed-order representation of GMT20 Appendix B
(arXiv:1904.07526).
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

private theorem embedSplitModes_normalize_nonemptyWord {m d : ℕ} (hd : d ≠ 0)
    (c : ℂ) (v : Fin d → GeneratorSpace m) :
    let W := embedSplitModes m (ExteriorAlgebra.ιMulti ℂ d v)
    scalarPart W = 0 ∧ ExteriorAlgebra.map (splitModeGen m) (rescaleEven c W) =
      c^(d/2) • ExteriorAlgebra.ιMulti ℂ d v := by
  intro W
  constructor
  · change scalarPart (phiEmbed (ExteriorAlgebra.map
      (extSiteMap (identityModeProbe m) (identityModeProbe m)) (ExteriorAlgebra.ιMulti ℂ d v))) = 0
    rw [scalarPart_phiEmbed, ExteriorAlgebra.map_apply_ιMulti, algebraMapInv_eq_coord_empty]
    exact coord_ιMulti_eq_zero_of_card_ne _ (U := ∅) (by simpa using Ne.symm hd)
  · let e := phiEmbedGen.comp (extSiteMap (identityModeProbe m) (identityModeProbe m))
    have hw : W = ExteriorAlgebra.ιMulti ℂ d (e ∘ v) := by
      simp only [W, embedSplitModes, AlgHom.comp_apply, phiEmbed,
        ExteriorAlgebra.map_apply_ιMulti, e, Function.comp_def, LinearMap.comp_apply]
    have hmem : W ∈ ⋀[ℂ]^d (Gen m) :=
      hw.symm ▸ ExteriorAlgebra.ιMulti_range ℂ d ⟨e ∘ v, rfl⟩
    rw [rescaleEven_of_mem_exteriorPower c W hmem, map_smul]
    congr 1
    simp only [W, embedSplitModes, phiEmbed, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
      splitModeGen_embedSplitModes, ExteriorAlgebra.map_id, AlgHom.id_apply]

/-- At a successor shell, the actual normalized mode carry drops the
vacuum words and reweights every other word by its own valence. The
prescribed local subtraction is the separate local polynomial. -/
theorem taylorUnprojectedModeHistory_succ_eq_orderedCarry_of_shellWords
    (P : GMT20Parameters) (c0 t L : ℝ) (z : ℕ → ℂ) (r : ℕ → ℕ → LocalValues) (k n : ℕ)
    {I : Type*} [Fintype I] (valence : I → ℕ) (weight : I → ℂ)
    (word : (a : I) → Fin (valence a) → GeneratorSpace (irDim c0 L))
    (hwords :
      let W q := ExteriorAlgebra.map (splitModeGen (irDim c0 L))
        (rescaleEven (1+z k)⁻¹ (P.taylorUnprojectedModeHistory c0 t L z r k q) +
          if q = 0 then (t : ℂ) • localQuartic c0 L else 0)
      siteLogTotalOrder (Matrix.diagonal (P.shellCovariance c0 L k (z k))) W (n+1) =
        ∑ a, weight a • ExteriorAlgebra.ιMulti ℂ (valence a) (word a)) (c : ℂ) :
    ExteriorAlgebra.map (splitModeGen (irDim c0 L))
        (rescaleEven c (P.taylorUnprojectedModeHistory c0 t L z r (k+1) n)) =
      (∑ a, if valence a = 0 then 0 else
        (c^(valence a/2)*weight a) • ExteriorAlgebra.ιMulti ℂ (valence a) (word a)) -
      ExteriorAlgebra.map (splitModeGen (irDim c0 L))
        (rescaleEven c (localValuesPolynomial c0 L (r k n))) := by
  classical
  let d := irDim c0 L
  let E := (embedSplitModes d).toLinearMap
  let N := (ExteriorAlgebra.map (splitModeGen d)).toLinearMap.comp (rescaleEven c)
  let A := (Algebra.ofId ℂ (Alg d)).toLinearMap
  let M := N.comp (E - A.comp (scalarPart.comp E))
  let X := ∑ a, weight a • ExteriorAlgebra.ιMulti ℂ (valence a) (word a)
  have hstep : P.taylorUnprojectedModeHistory c0 t L z r (k+1) n =
      E X - A (scalarPart (E X)) - localValuesPolynomial c0 L (r k n) := by
    unfold taylorUnprojectedModeHistory
    change _ = embedSplitModes d X - algebraMap ℂ _ (scalarPart (embedSplitModes d X)) -
      localValuesPolynomial c0 L (r k n)
    dsimp only at hwords ⊢
    rw [hwords]
  rw [hstep]
  change N (E X - A (scalarPart (E X)) - localValuesPolynomial c0 L (r k n)) = _
  rw [map_sub]
  change M X - _ = _
  congr 1
  unfold X
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul]
  by_cases ha : valence a = 0
  · rw [ite_eq_left ha]
    have hz {l : ℕ} (hl : l = 0) (v : Fin l → GeneratorSpace d) :
        ExteriorAlgebra.ιMulti ℂ l v = 1 := by
      subst l
      exact ExteriorAlgebra.ιMulti_zero_apply _
    rw [hz ha]
    simp [M, E, A, N, scalarPart_one]
  · rw [ite_eq_right ha]
    obtain ⟨h₀,hc⟩ := embedSplitModes_normalize_nonemptyWord ha c (word a)
    change weight a • N (embedSplitModes d _ - algebraMap ℂ _ (scalarPart (embedSplitModes d _))) = _
    rw [h₀, map_zero, sub_zero]
    change weight a • ExteriorAlgebra.map (splitModeGen d) (rescaleEven c (embedSplitModes d _)) = _
    rw [hc, smul_smul]
    exact congrArg (fun x : ℂ => x • ExteriorAlgebra.ιMulti ℂ (valence a) (word a))
      (mul_comm (weight a) (c^(valence a/2)))

end TiltedIsing.Impl.Reference.GMT20Parameters
