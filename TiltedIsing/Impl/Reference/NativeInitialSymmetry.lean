-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeSourceSymmetry
public import TiltedIsing.Impl.Reference.UVRestart
import all TiltedIsing.Impl.Reference.NativeSourceSymmetry
import all TiltedIsing.Impl.Reference.C3QuarticQuarterTurnUV
import all TiltedIsing.Impl.Reference.C3QuarticQuarterTurnFlow
import all TiltedIsing.Impl.Reference.C3QuarticConjugateRestart
import all TiltedIsing.Impl.Reference.C3QuarticPhaseModes
import all TiltedIsing.Impl.Reference.C3QuarticPreparedQuarterTurn
import all TiltedIsing.Impl.Reference.C3QuarticQuarterTurnShell
import Mathlib.Tactic

/-! # Flavour charge and quarter-turn of the initial column

The initial column of the native lag recursion propagates the calibrated UV
source insertion at scale `0`, with its local density subtracted at the
finite-volume probe. This file proves the analogue of `nativeChargeMap_uvRestart`
for that insertion: it is charge neutral for every coupling and period, and at
each finite UV cutoff its logarithm is a quarter-turn eigenvector with the
eigenvalue `iω` of the unit density. The quarter-turn passes to the cutoff
limit wherever the coefficients converge (`NativeUVInteractionLimit`), as it
does for the ordinary restart. Consequently every trimmed iterate of the
initial remainder is charge neutral, and a quarter-turn eigenvector there.
-/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- An algebra map that fixes scalar parts commutes with the one-source logarithm. -/
theorem algHom_logInsertion {m : ℕ} (Φ : Alg m →ₐ[ℂ] Alg m)
    (hscalar : ∀ x, scalarPart (Φ x) = scalarPart x) (W dW : Alg m) :
    Φ (gmt20NativeLogInsertion W dW) = gmt20NativeLogInsertion (Φ W) (Φ dW) := by
  have key : ∀ y, Φ (y - algebraMap ℂ (Alg m) (scalarPart y)) =
      Φ y - algebraMap ℂ (Alg m) (scalarPart (Φ y)) := by
    intro y
    rw [map_sub, AlgHom.commutes, hscalar]
  unfold gmt20NativeLogInsertion
  dsimp only
  rw [key]
  simp only [map_mul, map_smul, map_sum, map_pow, map_sub, map_one, hscalar]

/-- The finite-cutoff marked UV logarithm of the diagonal source insertion. -/
@[expose] noncomputable def nativeUVSourceLog (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (w : ℤˣ) (N : ℤ) : Alg (irDim c L) :=
  gmt20NativeLogInsertion (gmt20NativeUVWeight P χ c v g L N)
    (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
      (partialWick (gmt20NativeUVCovariance P χ c L N)
        (expTrunc (substitute (gmt20NativeUVVertex P χ v g L N)) *
          substitute (gmt20NativeUVInsertion P χ L N w w))))

theorem gmt20NativeSourcePotential_zero_eq (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (g : ℂ) (w : ℤˣ) (L : ℝ) :
    gmt20NativeSourcePotential P χ c v g w w 0 L =
      ∑ S, limUnder atTop (fun N => (basis _).repr (nativeUVSourceLog P χ c v g L w N) S) •
        basis _ S := rfl

/-! ### Flavour charge -/

theorem nativeChargeMap_uvInsertion (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (L : ℝ) (N : ℤ) (w : ℤˣ) :
    nativeChargeMap (gmt20NativeUVRadius N) L (gmt20NativeUVInsertion P χ L N w w) =
      gmt20NativeUVInsertion P χ L N w w := by
  classical
  let b := gmt20NativeUVRadius N
  have hF (n : ℤ × ℤ) : nativeChargeMap b L
      (if χ.cutoff P L N n = 0 then 0 else phiMode b L true n w * phiMode b L false n w) =
      (if χ.cutoff P L N n = 0 then 0 else phiMode b L true n w * phiMode b L false n w) := by
    by_cases h : χ.cutoff P L N n = 0
    · simp only [h, ite_true, map_zero]
    · simp only [h, ite_false, map_mul, nativeChargeMap_phiMode, ite_true, Bool.false_eq_true,
        smul_mul_smul_comm, mul_inv_cancel₀ (nativeChiralityCharge_ne_zero _), one_smul]
  change nativeChargeMap b L ((((P.Z : ℂ) * (L : ℂ) ^ 2)⁻¹) • ∑ n ∈ irModes b L,
      (if χ.cutoff P L N n = 0 then 0 else phiMode b L true n w * phiMode b L false n w)) = _
  rw [map_smul, map_sum]
  simp only [hF]
  rfl

theorem nativeChargeMap_uvSourceLog (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (w : ℤˣ) (N : ℤ) :
    nativeChargeMap c L (nativeUVSourceLog P χ c v g L w N) = nativeUVSourceLog P χ c v g L w N := by
  unfold nativeUVSourceLog
  rw [algHom_logInsertion _ (scalarPart_nativeChargeMap c L), nativeChargeMap_uvWeight,
    nativeChargeMap_restrict, nativeChargeMap_partialWick, map_mul, nativeChargeMap_expTrunc,
    nativeChargeMap_substitute, nativeChargeMap_substitute, nativeChargeMap_uvVertex,
    nativeChargeMap_uvInsertion]

/-- The UV source restart of a diagonal density is charge neutral, for every coupling and
period. No convergence in the cutoff is needed: charged coefficients vanish at every cutoff. -/
theorem nativeChargeMap_sourcePotential_zero (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (g : ℂ) (w : ℤˣ) (L : ℝ) :
    nativeChargeMap c L (gmt20NativeSourcePotential P χ c v g w w 0 L) =
      gmt20NativeSourcePotential P χ c v g w w 0 L := by
  rw [gmt20NativeSourcePotential_zero_eq, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [map_smul, nativeChargeMap, torus_basis, smul_smul]
  congr 1
  exact limUnder_coeff_mul_prod_of_torus (nativeChargeWeight c L)
    (fun N => nativeUVSourceLog P χ c v g L w N)
    (fun N => nativeChargeMap_uvSourceLog P χ c v g L w N) S

/-! ### The initial input and its iterates -/

/-- The calibrated initial insertion with its local density subtracted at the probe. -/
@[expose] noncomputable def nativeInitialInput (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (L : ℝ) : Alg (irDim (packet7InitialRadius D) L) :=
  nativeCalibratedInsertion D g w L 0 - nativeFiniteDensity D g w L 0 • nativeSourceUnit D g w L 0

/-- The trimmed iterate that enters the initial column. -/
@[expose] noncomputable def nativeInitialIterate (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (L : ℝ) (j : ℕ) : Alg (irDim (packet7InitialRadius D) L) :=
  sourceRemainderEvolution (nativeReceivingRemainder D g w L) 0 j (nativeInitialInput D g w L)

theorem nativeInitialColumn_eq_read_iterate (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (L : ℝ) (j : ℕ) :
    nativeInitialColumn D g w L j =
      nativeOutgoingProbe D g w L (j + 1) (nativeReceivingTransfer D g L j
        (nativeInitialIterate D g w L j)) := rfl

theorem nativeChargeMap_initialInput (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) :
    nativeChargeMap (packet7InitialRadius D) L (nativeInitialInput D g w L) =
      nativeInitialInput D g w L := by
  unfold nativeInitialInput nativeCalibratedInsertion
  rw [map_sub, map_smul, map_smul, nativeChargeMap_sourcePotential_zero, nativeChargeMap_sourceUnit]

/-- Every iterate of the initial remainder is charge neutral. -/
theorem nativeChargeMap_initialIterate (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (j : ℕ) :
    nativeChargeMap (packet7InitialRadius D) L (nativeInitialIterate D g w L j) =
      nativeInitialIterate D g w L j := by
  let Φ := (nativeChargeMap (packet7InitialRadius D) L).toLinearMap
  have hT : ∀ k x, Φ (nativeReceivingTransfer D g L k x) = nativeReceivingTransfer D g L k (Φ x) := by
    intro k x
    simp only [Φ, AlgHom.toLinearMap_apply]
    exact nativeChargeMap_sourceTransfer (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g k L x
  have hunit : ∀ k, Φ (nativeSourceUnit D g w L k) = (1 : ℂ) • nativeSourceUnit D g w L k :=
    fun k => by
      simp only [Φ, AlgHom.toLinearMap_apply, one_smul]
      exact nativeChargeMap_sourceUnit D g w L k
  have hR : ∀ k x, Φ x = (1 : ℂ) • x → Φ (nativeReceivingRemainder D g w L k x) =
      (1 : ℂ) • nativeReceivingRemainder D g w L k x :=
    fun k x hx => trimSourceTransfer_eigen (nativeReceivingTransfer D g L)
      (nativeOutgoingProbe D g w L) (nativeSourceUnit D g w L) Φ 1 hT hunit k hx
  have h := sourceRemainderEvolution_eigen (nativeReceivingRemainder D g w L) Φ 1 hR 0 j
    (x := nativeInitialInput D g w L) (by
      simp only [Φ, AlgHom.toLinearMap_apply, one_smul]
      exact nativeChargeMap_initialInput D g w L)
  simp only [Φ, AlgHom.toLinearMap_apply, one_smul] at h
  exact h

/-! ### Quarter-turn at finite cutoff -/

theorem gmt20NativeUVRadius_pos (N : ℤ) : 0 < gmt20NativeUVRadius N := by
  unfold gmt20NativeUVRadius; positivity

theorem quarterTurn_uvInsertion (P : GMT20Parameters) (χ : GMT20NativeUVProfile) {L : ℝ}
    (hL : 0 < L) (N : ℤ) (w : ℤˣ) :
    packet7C3QuarterTurnMap (gmt20NativeUVRadius_pos N) hL (gmt20NativeUVInsertion P χ L N w w) =
      (Complex.I * ((w : ℤ) : ℂ)) • gmt20NativeUVInsertion P χ L N w w := by
  classical
  let b := gmt20NativeUVRadius N
  let hb : 0 < b := gmt20NativeUVRadius_pos N
  let Q := packet7C3QuarterTurnMap hb hL
  let μ := Complex.I * ((w : ℤ) : ℂ)
  let F (n : ℤ × ℤ) : Alg (irDim b L) :=
    if χ.cutoff P L N n = 0 then 0 else phiMode b L true n w * phiMode b L false n w
  have hQ (n : ℤ × ℤ) : Q (F n) = μ • F (referenceDensityQuarterTurn n) := by
    by_cases h : χ.cutoff P L N n = 0
    · simp only [F, quarterTurn_cutoff, h, ite_true, map_zero, smul_zero]
    · simp only [F, quarterTurn_cutoff, h, ite_false, map_mul, Q,
        packet7C3QuarterTurnMap_phiMode, ite_true, Bool.false_eq_true, one_smul, smul_mul_assoc, μ]
  change Q ((((P.Z : ℂ) * (L : ℂ) ^ 2)⁻¹) • ∑ n ∈ irModes b L, F n) =
    μ • ((((P.Z : ℂ) * (L : ℂ) ^ 2)⁻¹) • ∑ n ∈ irModes b L, F n)
  rw [map_smul, map_sum]
  simp only [hQ, ← Finset.smul_sum]
  rw [packet7C3QuarterTurn_sum_modes hb hL F, smul_comm]

private theorem quarterTurn_uvCovariance (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (c : ℝ) {L : ℝ} (hL : 0 < L) (N : ℤ) (x : Alg (irDim (gmt20NativeUVRadius N) L)) :
    packet7C3QuarterTurnMap (gmt20NativeUVRadius_pos N) hL (partialWick (gmt20NativeUVCovariance P χ c L N) x) =
      partialWick (gmt20NativeUVCovariance P χ c L N) (packet7C3QuarterTurnMap (gmt20NativeUVRadius_pos N) hL x) := by
  let b := gmt20NativeUVRadius N
  have hb : 0 < b := gmt20NativeUVRadius_pos N
  let e := packet7C3ModeRelabel referenceDensityQuarterTurnEquiv
    (packet7C3QuarterTurn_mem_irModes hb hL) (Equiv.refl ℤˣ)
  let ω (i : Fin (irDim b L)) := Complex.I * ((((irEquiv b L).symm i).2 : ℤ) : ℂ)
  let C := gmt20NativeUVCovariance P χ c L N
  have hC : ∀ i, C i = ω i * C (e i) := by
    intro i
    obtain ⟨⟨n,w⟩,rfl⟩ := (irEquiv b L).surjective i
    rw [show e (irEquiv b L (n,w)) = irEquiv b L
      (⟨referenceDensityQuarterTurn n.val, (packet7C3QuarterTurn_mem_irModes hb hL n.val).2 n.property⟩,w)
      from packet7C3ModeRelabel_apply _ _ _ _ _]
    simp only [C, b, ω, gmt20NativeUVCovariance, Equiv.symm_apply_apply, quarterTurn_cutoff,
      irCutoff, adaptedMode_quarterTurn_norm, nativeDispersion_quarterTurn]
    let a : ℂ := (L : ℂ)^2 * ((χ.cutoff P L N n.val -
      P.irCutoff c 0 (adaptedMode L n.val) : ℝ) : ℂ)
    let d := P.dispersion w (P.modeMomentum L n.val)
    let p : ℂ := Complex.I * ((w : ℤ) : ℂ)
    change a / d = p * (a / (p * d))
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    calc
      a * d⁻¹ = (a * d⁻¹) * (p * p⁻¹) := by
        rw [mul_inv_cancel₀ (quarterTurn_phase_ne_zero w), mul_one]
      _ = p * (a * (d⁻¹ * p⁻¹)) := by ring
  unfold packet7C3QuarterTurnMap
  exact phaseModeMap_partialWick_of_covariance e ω C C hC x

/-- At every cutoff large enough to contain the retained modes, the marked UV logarithm of the
diagonal density of chirality `w` is a quarter-turn eigenvector with eigenvalue `iw`. -/
theorem quarterTurn_uvSourceLog (P : GMT20Parameters) (χ : GMT20NativeUVProfile) {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) (v : GMT20NativePotential) (g : ℂ) (w : ℤˣ) (N : ℤ)
    (hcb : irModes c L ⊆ irModes (gmt20NativeUVRadius N) L) :
    packet7C3QuarterTurnMap hc hL (nativeUVSourceLog P χ c v g L w N) =
      (Complex.I * ((w : ℤ) : ℂ)) • nativeUVSourceLog P χ c v g L w N := by
  have hb := gmt20NativeUVRadius_pos N
  have hv : packet7C3QuarterTurnMap hb hL (gmt20NativeUVVertex P χ v g L N) =
      gmt20NativeUVVertex P χ v g L N := quarterTurn_uvVertex P χ v g L hL N
  unfold nativeUVSourceLog
  rw [algHom_logInsertion _ (quarterTurn_scalarPart hc hL),
    packet7C3QuarterTurnMap_uvWeight P χ hc hL v g N hcb, quarterTurn_restrict hb hc hL hcb,
    quarterTurn_uvCovariance, map_mul, quarterTurn_expTrunc hb hL, quarterTurn_substitute hb hL,
    quarterTurn_substitute hb hL, hv, quarterTurn_uvInsertion, map_smul, mul_smul_comm, map_smul,
    map_smul, ← logInsertionLinear_apply, ← logInsertionLinear_apply, map_smul]

/-! ### Quarter-turn of the restart and of the initial iterates -/

/-- Wherever the UV interaction coefficients converge, the coefficients of the marked UV
logarithm converge to those of the native source restart. -/
theorem nativeUVSourceLog_coord_tendsto_of_uvInteractionLimit
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (v : GMT20NativePotential)
    (g : ℂ) {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (w : ℤˣ) {H : Alg (irDim c L)}
    (hUV : NativeUVInteractionLimit P χ v g c L w H) (S : Finset (Fin (4 * irDim c L))) :
    Tendsto (fun N => (basis _).coord S (nativeUVSourceLog P χ c v g L w N)) atTop
      (𝓝 ((basis _).coord S (gmt20NativeSourcePotential P χ c v g w w 0 L))) := by
  let B := (P.Z : ℂ)⁻¹ • localQuadratic c L (fun a => if a = w then 1 else 0) (fun _ => (0, 0))
  have hscale : ∀ᶠ N : ℤ in atTop, c ≤ (2 : ℝ) ^ N := by
    obtain ⟨n, hn⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop c)
    filter_upwards [eventually_ge_atTop (n : ℤ)] with N hN
    apply (hn n le_rfl).trans
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) hN
  rw [nativeSourceRestart_eq_free_add_of_uvInteractionLimit P χ v g hc hL w hUV]
  simp only [Module.Basis.coord_apply, map_add]
  refine (tendsto_const_nhds.add (hUV.coefficients S)).congr' ?_
  filter_upwards [hscale, hUV.vacuum] with N hN hW
  have hsplit := nativeUVInsertion_eq_local_add_interaction_of_vacuum P χ v g hc hL hN w hW
  dsimp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hsplit
  simpa only [B, map_add, Finsupp.add_apply, nativeUVInteractionInsertion, nativeUVSourceLog,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply] using
    (congrArg (fun A : Alg (irDim c L) => (basis _).repr A S) hsplit).symm

/-- **Conditional helper.** Wherever the UV interaction coefficients converge, the native
source restart of the diagonal density of chirality `w` is a quarter-turn eigenvector with
eigenvalue `iw`. -/
theorem quarterTurn_sourcePotential_zero_of_uvInteractionLimit
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (v : GMT20NativePotential)
    (g : ℂ) {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (w : ℤˣ) {H : Alg (irDim c L)}
    (hUV : NativeUVInteractionLimit P χ v g c L w H) :
    packet7C3QuarterTurnMap hc hL (gmt20NativeSourcePotential P χ c v g w w 0 L) =
      (Complex.I * ((w : ℤ) : ℂ)) • gmt20NativeSourcePotential P χ c v g w w 0 L := by
  let X N := nativeUVSourceLog P χ c v g L w N
  let V := gmt20NativeSourcePotential P χ c v g w w 0 L
  let μ := Complex.I * ((w : ℤ) : ℂ)
  have hX := nativeUVSourceLog_coord_tendsto_of_uvInteractionLimit P χ v g hc hL w hUV
  apply (basis (irDim c L)).ext_elem_iff.mpr
  intro S
  have hMap := quarterTurn_coord_tendsto hc hL X V hX S
  have hEq : ∀ᶠ N in atTop, (basis _).coord S (packet7C3QuarterTurnMap hc hL (X N)) =
      μ * (basis _).coord S (X N) := by
    filter_upwards [retainedModes_eventually_uv (c := c) hL] with N hcb
    rw [quarterTurn_uvSourceLog P χ hc hL v g w N hcb, map_smul, smul_eq_mul]
  have hlim := tendsto_nhds_unique hMap (((hX S).const_mul μ).congr' (hEq.mono fun _ h => h.symm))
  simpa only [Module.Basis.coord_apply, map_smul, Finsupp.smul_apply, smul_eq_mul] using hlim

/-- **Conditional helper.** The initial input is a quarter-turn eigenvector with eigenvalue
`iw` wherever the UV interaction coefficients converge. -/
theorem quarterTurn_initialInput_of_uvInteractionLimit (D : AdaptedInfraredCutoffData) (g : ℂ)
    (w : ℤˣ) {L : ℝ} (hL : 0 < L) {H : Alg (irDim (packet7InitialRadius D) L)}
    (hUV : NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian g
      (packet7InitialRadius D) L w H) :
    packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL (nativeInitialInput D g w L) =
      (Complex.I * ((w : ℤ) : ℂ)) • nativeInitialInput D g w L := by
  unfold nativeInitialInput nativeCalibratedInsertion
  rw [map_sub, map_smul, map_smul, quarterTurn_sourcePotential_zero_of_uvInteractionLimit _ _ _ _
    (packet7InitialRadius_pos D) hL w hUV, quarterTurn_sourceUnit D g w hL 0, smul_sub,
    smul_comm _ (Complex.I * ((w : ℤ) : ℂ)), smul_comm (nativeFiniteDensity D g w L 0)]

/-- **Conditional helper.** On the disc, every iterate of the initial remainder is a
quarter-turn eigenvector with eigenvalue `iw`, at each period where the UV interaction
coefficients converge. -/
theorem quarterTurn_initialIterate_of_uvInteractionLimit (D : AdaptedInfraredCutoffData) :
    ∃ γ > 0, ∀ g : ℂ, ‖g / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ →
      ∀ (w : ℤˣ) (L : ℝ) (hL : 0 < L), 1 ≤ (packet7InitialRadius D / 2) * L →
        ∀ {H : Alg (irDim (packet7InitialRadius D) L)},
          NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian g
            (packet7InitialRadius D) L w H → ∀ j : ℕ,
          packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL (nativeInitialIterate D g w L j) =
            (Complex.I * ((w : ℤ) : ℂ)) • nativeInitialIterate D g w L j := by
  obtain ⟨γ, hγ, H⟩ := nativeReceivingTransfer_quarterTurn D
  refine ⟨γ, hγ, fun g hg w L hL hcL _ hUV j => ?_⟩
  let Φ := (packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL).toLinearMap
  let μ := Complex.I * ((w : ℤ) : ℂ)
  have hT : ∀ k x, Φ (nativeReceivingTransfer D g L k x) = nativeReceivingTransfer D g L k (Φ x) :=
    fun k x => by
      simp only [Φ, AlgHom.toLinearMap_apply]
      exact H g hg L hL hcL k x
  have hunit : ∀ k, Φ (nativeSourceUnit D g w L k) = μ • nativeSourceUnit D g w L k :=
    fun k => by
      simp only [Φ, AlgHom.toLinearMap_apply]
      exact quarterTurn_sourceUnit D g w hL k
  have hR : ∀ k x, Φ x = μ • x → Φ (nativeReceivingRemainder D g w L k x) =
      μ • nativeReceivingRemainder D g w L k x :=
    fun k x hx => trimSourceTransfer_eigen (nativeReceivingTransfer D g L)
      (nativeOutgoingProbe D g w L) (nativeSourceUnit D g w L) Φ μ hT hunit k hx
  have h := sourceRemainderEvolution_eigen (nativeReceivingRemainder D g w L) Φ μ hR 0 j
    (x := nativeInitialInput D g w L) (by
      simp only [Φ, AlgHom.toLinearMap_apply]
      exact quarterTurn_initialInput_of_uvInteractionLimit D g w hL hUV)
  simp only [Φ, AlgHom.toLinearMap_apply] at h
  exact h

end TiltedIsing.Impl.Reference.Packet7R1
