-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalSampledTaylorDifference
public import TiltedIsing.Impl.Reference.GMT17PureLocalDerivativeSites
import Mathlib.Tactic

/-!
# Coordinate jets for the Taylor-trimmed reference interaction

The enlarged carrier includes coordinate derivatives through order two
in each axis for both colors. Orders zero, one and two in total suffice
for the Taylor remainder on a single field. All support labels are
finite, so the same exterior algebra and BBF API can be used on this
carrier. The readout agrees with the derivative-weighted sample fields.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock SiteCluster

variable (c0 : ℝ)

/-- The two coordinate orders of a sampled jet. -/
abbrev TaylorJetOrder := Fin 3 × Fin 3

/-- A site, chirality and coordinate derivative label. -/
abbrev TaylorJetSite (N : ℕ) := ProbeSite N × TaylorJetOrder

/-- The common index set size for the black and white jet fields. -/
noncomputable def taylorJetDim (N : ℕ) := Fintype.card (TaylorJetSite N)

/-- Enumeration of the jet fields. -/
noncomputable def taylorJetEquiv (N : ℕ) : TaylorJetSite N ≃ Fin (taylorJetDim N) :=
  Fintype.equivFin _

/-- Monomial momentum multiplier of a coordinate jet. -/
noncomputable def taylorJetMultiplier (a : TaylorJetOrder) (q : ℝ × ℝ) : ℂ :=
  (q.1 : ℂ) ^ (a.1 : ℕ) * (q.2 : ℂ) ^ (a.2 : ℕ)

/-- Fourier coefficients of a jet field, including its chirality and color. -/
noncomputable def taylorJetProbe (L : ℝ) (N : ℕ) (plus : Bool)
    (s : Fin (taylorJetDim N)) (i : Fin (irDim c0 L)) : ℂ :=
  let j := (taylorJetEquiv N).symm s
  (if plus then probeWhite c0 L N (probeEquiv N j.1) i
    else probeBlack c0 L N (probeEquiv N j.1) i) *
    taylorJetMultiplier j.2 (adaptedMode L ((irEquiv c0 L).symm i).1.1)

/-- The jet-site algebra contains a generator for every label in each color. -/
noncomputable def taylorJetGenerator (N : ℕ) (plus : Bool) (s : TaylorJetSite N) :
    Algebra (taylorJetDim N) :=
  ExteriorAlgebra.ι ℂ (if plus then whiteVector (taylorJetEquiv N s)
    else blackVector (taylorJetEquiv N s))

/-- External mode readout of the jet algebra. -/
noncomputable def taylorJetReadout (L : ℝ) (N : ℕ) :
    Algebra (taylorJetDim N) →ₐ[ℂ] Alg (irDim c0 L) :=
  phiEmbed.comp (ExteriorAlgebra.map
    (extSiteMap (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)))

/-- The jet readout gives the same multiplier-weighted fields used in
the signed grid expansion of the first and second Taylor remainders. -/
theorem taylorJetReadout_generator (L : ℝ) (N : ℕ) (plus : Bool) (s : TaylorJetSite N) :
    taylorJetReadout c0 L N (taylorJetGenerator N plus s) =
      modeWeightedPositionField c0 L N plus s.1.2
        (fun n => taylorJetMultiplier s.2 (adaptedMode L n)) s.1.1 := by
  cases plus <;> simp only [taylorJetReadout, taylorJetGenerator, ite_true, ite_false,
    Bool.false_eq_true, AlgHom.comp_apply, ExteriorAlgebra.map_apply_ι, phiEmbed, extSiteMap_black,
    extSiteMap_white, map_sum, map_smul, phiEmbedGen_phiGen_phiIdx]
  all_goals
    rw [← (irEquiv c0 L).sum_comp, Fintype.sum_prod_type]
    unfold modeWeightedPositionField
    rw [← Finset.sum_coe_sort (irModes c0 L)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_eq_single s.1.2]
    · simp only [taylorJetProbe, Equiv.symm_apply_apply, probeBlack, probeWhite, ite_true,
        probeCoeff, Bool.false_eq_true, ite_false, phiMode, dite_eq_left n.2, phi, gen,
        signedSamplePhase]
    · intro w _ hw
      simp [taylorJetProbe, probeBlack, probeWhite, hw]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The shell frequency bound pays one inverse scale per derivative. -/
theorem norm_taylorJetMultiplier_le_of_planeNorm_le {q : ℝ × ℝ} {s : ℝ}
    (hq : planeNorm q ≤ s) (a : TaylorJetOrder) :
    ‖taylorJetMultiplier a q‖ ≤ s ^ ((a.1 : ℕ) + (a.2 : ℕ)) := by
  have hs : 0 ≤ s := (planeNorm_nonneg _).trans hq
  rw [taylorJetMultiplier, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, pow_add]
  exact mul_le_mul
    (pow_le_pow_left₀ (abs_nonneg _) ((abs_fst_le_planeNorm q).trans hq) _)
    (pow_le_pow_left₀ (abs_nonneg _) ((abs_snd_le_planeNorm q).trans hq) _)
    (pow_nonneg (abs_nonneg _) _) (pow_nonneg hs _)

end TiltedIsing.Impl.Reference.GMT20Parameters
