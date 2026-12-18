-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTranslationNorm
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTrimPatches
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorTranslationNorm

/-! # Taylor sectors after translation averaging

The signed translation reindexes the coefficients and keeps every jet
order. In particular averaging after a Taylor subtraction preserves
the derivative reserve used by the next carry and the corner readout.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open SiteCluster TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- A signed translation carries each irrelevant sector to itself. -/
theorem taylorJetTranslate_irrelevant_of_support {N : ℕ} (a : Fin N × Fin N)
    (Y : Algebra (taylorJetDim N))
    (hY : ∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 →
      Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
        ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2)
    (S : Finset (Fin (2*taylorJetDim N)))
    (hS : (monomialBasis (taylorJetDim N)).repr (taylorJetTranslate a Y) S ≠ 0) :
    Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
      ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2 := by
  let e := taylorJetGeneratorShift a
  obtain ⟨U, rfl⟩ := (Equiv.finsetCongr e).surjective S
  have ha (i : Fin (2*taylorJetDim N)) : ‖wrapSign ((taylorJetEquiv N).symm (genSite i)).1.1 a‖ = 1 := by
    have h := congrArg norm (wrapSign_mul_self ((taylorJetEquiv N).symm (genSite i)).1.1 a)
    rw [norm_mul, norm_one] at h
    nlinarith [norm_nonneg (wrapSign ((taylorJetEquiv N).symm (genSite i)).1.1 a)]
  have hnorm := norm_repr_map_signedPerm
    (firstStepGaussianLinearGeneratorMap (taylorJetShiftRows a) (taylorJetShiftRows a)) e
    (fun i => wrapSign ((taylorJetEquiv N).symm (genSite i)).1.1 a)
    ha (firstStepGaussianLinearGeneratorMap_taylorJetShift a) Y U
  have hn : (monomialBasis (taylorJetDim N)).repr Y U ≠ 0 := by
    intro h0
    apply hS
    apply norm_eq_zero.mp
    exact hnorm.trans (by rw [h0, norm_zero])
  have ho (i : Fin (2*taylorJetDim N)) :
      taylorJetDegree ((taylorJetEquiv N).symm (genSite (e i))).2 =
        taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2 := by
    rw [genSite_taylorJetGeneratorShift]
    simp only [taylorJetIndexShift, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  simpa only [Equiv.finsetCongr_apply, Finset.card_map, Finset.sum_map, Equiv.toEmbedding_apply, ho]
    using hY U hn

/-- Translation averaging of an irrelevant representative preserves
even valence and the total Taylor order of every surviving support. -/
theorem taylorJetGridAverage_irrelevant_of_support {N : ℕ}
    (Y : Algebra (taylorJetDim N))
    (hY : ∀ S, (monomialBasis (taylorJetDim N)).repr Y S ≠ 0 →
      Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
        ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2)
    (S : Finset (Fin (2*taylorJetDim N)))
    (hS : (monomialBasis (taylorJetDim N)).repr (taylorJetGridAverage N Y) S ≠ 0) :
    Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
      ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2 := by
  have hsum : (∑ a : Fin N × Fin N, (monomialBasis (taylorJetDim N)).repr (taylorJetTranslate a Y) S) ≠ 0 := by
    intro h0
    apply hS
    simp only [taylorJetGridAverage, LinearMap.smul_apply, LinearMap.sum_apply,
      AlgHom.toLinearMap_apply, map_smul, map_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply,
      h0, smul_zero]
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  exact taylorJetTranslate_irrelevant_of_support a Y hY S ha

end TiltedIsing.Impl.Reference.GMT20Parameters
