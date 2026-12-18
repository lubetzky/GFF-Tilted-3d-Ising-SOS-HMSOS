-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryUVRotation
import all TiltedIsing.Impl.Reference.SelectedOrdinaryUVRotation
import all TiltedIsing.Impl.Reference.SelectedOrdinaryMomentumAction
import all TiltedIsing.Impl.Reference.SelectedOrdinaryInversion
import all TiltedIsing.Impl.Reference.SelectedOrdinaryModePhase
import all TiltedIsing.Impl.Reference.SelectedUVStart
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVRestart
import all TiltedIsing.Impl.Reference.GMT20UVVertexComparison
import Mathlib.Tactic

/-! # Chiral reflection of the actual native UV and receiving potentials -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open scoped Topology

/-- Reflect the second antiperiodic momentum component. -/
@[expose] def nativeChiralReflection : Equiv.Perm (ℤ × ℤ) where
  toFun n := (n.1, -n.2 - 1)
  invFun n := (n.1, -n.2 - 1)
  left_inv n := by ext <;> simp
  right_inv n := by ext <;> simp

/-- Exchange the two chiralities. -/
@[expose] def nativeChiralitySwap : Equiv.Perm ℤˣ :=
  { toFun := fun w => -w
    invFun := fun w => -w
    left_inv := neg_neg
    right_inv := neg_neg }

private theorem nativeChiralitySwap_apply (w : ℤˣ) : nativeChiralitySwap w = -w := rfl

private theorem adaptedMode_nativeChiralReflection (L : ℝ) (n : ℤ × ℤ) :
    adaptedMode L (nativeChiralReflection n) = ((adaptedMode L n).1, -(adaptedMode L n).2) := by
  apply Prod.ext
  · rfl
  · have he : (nativeChiralReflection n).2 = -n.2 - 1 := rfl
    simp only [adaptedMode, he, Int.cast_sub, Int.cast_neg, Int.cast_one]
    ring

private theorem nativeChiralReflection_planeNorm (L : ℝ) (n : ℤ × ℤ) :
    planeNorm (adaptedMode L (nativeChiralReflection n)) = planeNorm (adaptedMode L n) := by
  rw [adaptedMode_nativeChiralReflection]
  simp [planeNorm]

/-- Chiral reflection preserves the exact retained mode carrier. -/
theorem nativeChiralReflection_mem_irModes {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (n : ℤ × ℤ) :
    nativeChiralReflection n ∈ irModes c L ↔ n ∈ irModes c L := by
  have hmem (k : ℤ × ℤ) : k ∈ irModes c L ↔ planeNorm (adaptedMode L k) < c :=
    ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => by_contra fun hn => (not_le_of_gt h) (le_planeNorm_of_not_mem_irModes hc hL hn)⟩
  rw [hmem, hmem, nativeChiralReflection_planeNorm]

private theorem native_dispersion_chiralReflection (P : GMT20Parameters)
    (L : ℝ) (n : ℤ × ℤ) (w : ℤˣ) :
    P.dispersion (nativeChiralitySwap w) (P.modeMomentum L (nativeChiralReflection n)) =
      P.dispersion w (P.modeMomentum L n) := by
  simp [modeMomentum, dispersion_chart, adaptedMode_nativeChiralReflection, nativeChiralitySwap_apply]

/-- The chiral reflection acts without a phase on the two field blocks. -/
@[expose] noncomputable def nativeChiralReflectionAction {c L : ℝ} (hc : 0 < c) (hL : 0 < L) :
    Alg (irDim c L) →ₐ[ℂ] Alg (irDim c L) :=
  nativeMomentumAction nativeChiralReflection (nativeChiralReflection_mem_irModes hc hL)
    nativeChiralitySwap (fun _ => 1)

private theorem nativePotential_fourier_chiralReflection (v : GMT20NativePotential) (q : ℝ × ℝ) :
    v.fourier (q.1,-q.2) = v.fourier q := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)
  have he : MeasurePreserving e volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg volume)
  unfold GMT20NativePotential.fourier
  rw [← he.integral_comp e.measurableEmbedding (fun x =>
    (v.toFun x : ℂ) * Complex.exp (-Complex.I * (dot (q.1,-q.2) x : ℂ)))]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have hv : v.toFun (e x) = v.toFun x := by
    apply v.radial
    change planeNorm (x.1,-x.2) = planeNorm x
    simp [planeNorm]
  have hd : dot (q.1,-q.2) (e x) = dot q x := by
    change q.1*x.1 + (-q.2)*(-x.2) = q.1*x.1 + q.2*x.2
    ring
  simp only [hv, hd]

private theorem nativeUVCutoff_chiralReflection (P : GMT20Parameters)
    (profile : GMT20NativeUVProfile) (L : ℝ) (N : ℤ) (n : ℤ × ℤ) :
    profile.cutoff P L N (nativeChiralReflection n) = profile.cutoff P L N n := by
  simp only [GMT20NativeUVProfile.cutoff, P.chartInv_modeMomentum, nativeChiralReflection_planeNorm]

private theorem four_fields_pair_commute {m : ℕ} (a b c d : Gen m) :
    (ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b) *
        (ExteriorAlgebra.ι ℂ c * ExteriorAlgebra.ι ℂ d) =
      (ExteriorAlgebra.ι ℂ c * ExteriorAlgebra.ι ℂ d) *
        (ExteriorAlgebra.ι ℂ a * ExteriorAlgebra.ι ℂ b) := by
  have h := ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm (R := ℂ) ![a,b] ![c,d]
  norm_num [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply] at h
  exact h

private theorem nativeUVVertex_chiralReflection (P : GMT20Parameters)
    (profile : GMT20NativeUVProfile) (v : GMT20NativePotential) (g : ℂ)
    {L : ℝ} (hL : 0 < L) (N : ℤ) :
    let b := gmt20NativeUVRadius N
    let hb : 0 < b := by unfold b gmt20NativeUVRadius; positivity
    nativeChiralReflectionAction hb hL (gmt20NativeUVVertex P profile v g L N) =
      gmt20NativeUVVertex P profile v g L N := by
  classical
  intro b hb
  let e := nativeChiralReflection
  let S := irModes b L
  let F (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :=
    if profile.cutoff P L N n = 0 then 0 else phiMode b L p n w
  let term (w : ℤˣ) (a d k m : ℤ × ℤ) := v.fourier (adaptedMode L a - adaptedMode L d) •
    ((F true a w * F false d w) * (F true k (-w) * F false m (-w)))
  have hF (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      nativeChiralReflectionAction hb hL (F p n w) = F p (e n) (-w) := by
    simp only [F, e, nativeUVCutoff_chiralReflection]
    by_cases h : profile.cutoff P L N n = 0
    · simp only [h, ite_true, map_zero]
    · simpa only [h, ite_false, nativeChiralReflectionAction, nativeChiralitySwap_apply,
        ite_self, one_smul] using nativeMomentumAction_phiMode nativeChiralReflection
          (nativeChiralReflection_mem_irModes hb hL) nativeChiralitySwap (fun _ => 1) p n w
  have hbal (a d k : ℤ × ℤ) : e (a-d+k) = e a-e d+e k := by
    apply Prod.ext <;> simp [e, nativeChiralReflection] <;> ring
  have htransfer (a d : ℤ × ℤ) :
      v.fourier (adaptedMode L (e a) - adaptedMode L (e d)) =
        v.fourier (adaptedMode L a - adaptedMode L d) := by
    rw [show adaptedMode L (e a) - adaptedMode L (e d) =
        ((adaptedMode L a - adaptedMode L d).1, -((adaptedMode L a - adaptedMode L d).2)) by
      simp only [e, adaptedMode_nativeChiralReflection]
      ext <;> simp <;> ring, nativePotential_fourier_chiralReflection]
  have hterm (a d k : ℤ × ℤ) :
      nativeChiralReflectionAction hb hL (term 1 a d k (a-d+k)) =
        term (-1) (e a) (e d) (e k) (e a-e d+e k) := by
    simp only [term, map_smul, map_mul, hF, hbal, htransfer, neg_neg]
  have hreindex (w : ℤˣ) :
      (∑ a ∈ S, ∑ d ∈ S, ∑ k ∈ S, term w (e a) (e d) (e k) (e a-e d+e k)) =
        ∑ a ∈ S, ∑ d ∈ S, ∑ k ∈ S, term w a d k (a-d+k) := by
    have he := nativeChiralReflection_mem_irModes hb hL
    rw [sum_irModes_perm e he (fun a => ∑ d ∈ S, ∑ k ∈ S, term w a (e d) (e k) (a-e d+e k))]
    apply Finset.sum_congr rfl
    intro a _
    rw [sum_irModes_perm e he (fun d => ∑ k ∈ S, term w a d (e k) (a-d+e k))]
    apply Finset.sum_congr rfl
    intro d _
    exact sum_irModes_perm e he (fun k => term w a d k (a-d+k))
  have hfield (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      ∃ u : Gen (irDim b L), ExteriorAlgebra.ι ℂ u = F p n w := by
    by_cases h : profile.cutoff P L N n = 0
    · exact ⟨0, by simp [F, h]⟩
    by_cases hk : n ∈ S
    · exact ⟨Pi.single (phiIdx (irEquiv b L (⟨n,hk⟩,w)) p) 1,
        by simp [F, h, phiMode, show n ∈ irModes b L from hk, phi, gen]⟩
    · exact ⟨0, by simp [F, h, phiMode, show n ∉ irModes b L from hk]⟩
  have hswap (w : ℤˣ) (a d k m : ℤ × ℤ) (hm : m = a-d+k) :
      term w a d k m = term (-w) k m a d := by
    have hd : adaptedMode L k - adaptedMode L m = -(adaptedMode L a - adaptedMode L d) := by
      subst m
      ext <;> simp [adaptedMode] <;> ring
    simp only [term, hd, nativePotential_fourier_neg, neg_neg]
    apply congrArg (fun X : Alg (irDim b L) => v.fourier (adaptedMode L a - adaptedMode L d) • X)
    obtain ⟨A, hA⟩ := hfield true a w
    obtain ⟨D, hD⟩ := hfield false d w
    obtain ⟨K, hK⟩ := hfield true k (-w)
    obtain ⟨M, hM⟩ := hfield false m (-w)
    rw [← hA, ← hD, ← hK, ← hM]
    exact four_fields_pair_commute A D K M
  let pairTerm (w : ℤˣ) (a k : (ℤ × ℤ) × (ℤ × ℤ)) :=
    if k.2 = a.1-a.2+k.1 then term w a.1 a.2 k.1 k.2 else 0
  have hswapPair (a k : (ℤ × ℤ) × (ℤ × ℤ)) :
      pairTerm (-1) a k = pairTerm 1 k a := by
    have he : k.2 = a.1-a.2+k.1 ↔ a.2 = k.1-k.2+a.1 := by
      constructor <;> intro h <;> rw [h] <;> abel
    dsimp only [pairTerm]
    by_cases h : k.2 = a.1-a.2+k.1
    · rw [ite_eq_left h, ite_eq_left (he.mp h)]
      simpa only [neg_neg] using hswap (-1) a.1 a.2 k.1 k.2 h
    · rw [ite_eq_right h, ite_eq_right (mt he.mpr h)]
  have hpair (w : ℤˣ) :
      (∑ a ∈ S ×ˢ S, ∑ k ∈ S ×ˢ S, pairTerm w a k) =
        ∑ a ∈ S, ∑ d ∈ S, ∑ k ∈ S, term w a d k (a-d+k) := by
    simp only [Finset.sum_product, pairTerm, Finset.sum_ite_eq']
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : a-d+k ∈ S
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      simp [term, F, phiMode, show a-d+k ∉ irModes b L from h]
  have hv : gmt20NativeUVVertex P profile v g L N =
      (g / (L : ℂ)^6) • ∑ a ∈ S, ∑ d ∈ S, ∑ k ∈ S, term 1 a d k (a-d+k) := by
    simp only [gmt20NativeUVVertex, term, S, b, F, mul_assoc]
  rw [hv]
  simp only [map_smul, map_sum, hterm, hreindex]
  apply congrArg ((g / (L : ℂ)^6) • ·)
  rw [← hpair (-1), ← hpair 1]
  simp only [hswapPair]
  exact Finset.sum_comm

private theorem nativeUVCovariance_chiralReflection (P : GMT20Parameters)
    (profile : GMT20NativeUVProfile) (c : ℝ) {L : ℝ} (hL : 0 < L) (N : ℤ) :
    let b := gmt20NativeUVRadius N
    let hb : 0 < b := by unfold b gmt20NativeUVRadius; positivity
    ∀ a : Fin (irDim b L), gmt20NativeUVCovariance P profile c L N
        (nativeMomentumPerm nativeChiralReflection (nativeChiralReflection_mem_irModes hb hL)
          nativeChiralitySwap a) = gmt20NativeUVCovariance P profile c L N a := by
  intro b hb a
  obtain ⟨⟨⟨n, hn⟩, w⟩, rfl⟩ := (irEquiv b L).surjective a
  rw [nativeMomentumPerm_apply nativeChiralReflection
    (nativeChiralReflection_mem_irModes hb hL) nativeChiralitySwap n hn w]
  dsimp only [b] at hn ⊢
  simp only [gmt20NativeUVCovariance, Equiv.symm_apply_apply, nativeUVCutoff_chiralReflection,
    irCutoff, nativeChiralReflection_planeNorm, native_dispersion_chiralReflection]

private theorem nativeShellCovariance_chiralReflection (P : GMT20Parameters) {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) (j : ℕ) (z : ℂ) (a : Fin (irDim c L)) :
    P.shellCovariance c L j z
      (nativeMomentumPerm nativeChiralReflection (nativeChiralReflection_mem_irModes hc hL)
        nativeChiralitySwap a) = P.shellCovariance c L j z a := by
  obtain ⟨⟨⟨n, hn⟩, w⟩, rfl⟩ := (irEquiv c L).surjective a
  rw [nativeMomentumPerm_apply nativeChiralReflection
    (nativeChiralReflection_mem_irModes hc hL) nativeChiralitySwap n hn w]
  simp only [GMT20Parameters.shellCovariance, Equiv.symm_apply_apply, absorbedShell, irShell, irCutoff,
    nativeChiralReflection_planeNorm, native_dispersion_chiralReflection]

/-- The finite UV weight preserves reflection along with chirality exchange
on the same retained carrier. -/
theorem nativeUVLog_chiralReflection (P : GMT20Parameters) (profile : GMT20NativeUVProfile)
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (v : GMT20NativePotential) (g : ℂ) (N : ℤ)
    (hbc : c ≤ gmt20NativeUVRadius N) :
    let W := logNormalized (gmt20NativeUVWeight P profile c v g L N)
    nativeChiralReflectionAction hc hL W = W := by
  intro W
  have hb := hc.trans_le hbc
  have hact {t : ℝ} (ht : 0 < t) :
      phasedModeMap (nativeMomentumPerm nativeChiralReflection
        (nativeChiralReflection_mem_irModes ht hL) nativeChiralitySwap) (fun _ => 1) =
      nativeChiralReflectionAction ht hL := rfl
  have hcov (a : Fin (irDim (gmt20NativeUVRadius N) L)) :
      1 * gmt20NativeUVCovariance P profile c L N
        (nativeMomentumPerm nativeChiralReflection (nativeChiralReflection_mem_irModes hb hL)
          nativeChiralitySwap a) = gmt20NativeUVCovariance P profile c L N a := by
    rw [one_mul]
    exact nativeUVCovariance_chiralReflection P profile c hL N a
  simp only [W, nativeChiralReflectionAction, nativeMomentumAction, phasedModeMap_logNormalized]
  rw [hact hc, gmt20NativeUVWeight]
  change logNormalized (nativeMomentumAction _ _ _ _ (gmt20NativeRestrictModes _ _ _ _)) = _
  rw [nativeRestrictModes_momentumAction hc hbc hL nativeChiralReflection
    (nativeChiralReflection_mem_irModes hc hL) (nativeChiralReflection_mem_irModes hb hL)]
  simp only [nativeMomentumAction, phasedModeMap_partialWick _ _ _ hcov,
    expTrunc, map_sum, map_smul, map_pow, phasedModeMap_substitute]
  rw [hact hb, nativeUVVertex_chiralReflection P profile v g hL N]

/-- The selected native finite trajectory has the chiral reflection at every
receiving depth, on one complex disc and every admissible period. -/
theorem nativeSelectedPotential_chiralReflection
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      ∀ (L : ℝ) (hL : 0 < L), 1 ≤ (c/2)*L →
        ∀ j, let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g j L
        nativeChiralReflectionAction (by
          have h := (packet7C3_selectedTopCarrier D).1
          linarith only [h]) hL V = V := by
  let l := s.val / (4 * (1 + b * s.val))
  let K := Icc l (1 / 2)
  have hl : 0 < l := div_pos s.property (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  have hpos : K ⊆ Ioi 0 := fun _ hw => hl.trans_le hw.1
  obtain ⟨γ,hγ,H⟩ := nativeOrdinaryUVRestart_coord_tendsto_and_hasSum_on_compact K isCompact_Icc hpos
  have hs : 0 < s.val^2 := pow_pos s.property 2
  refine ⟨γ * s.val^2, mul_pos hγ hs, ?_⟩
  intro i g hg D Q c L hL hSide j
  have hcK : c/2 ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hc : 0 < c := by
    have h : 0 < c/2 := hpos hcK
    linarith only [h]
  have hg' : ‖g / (Q.discriminant : ℂ)‖ < γ :=
    (norm_selected_div_discriminant_le P i g).trans_lt ((div_lt_iff₀ hs).mpr hg)
  induction j with
  | zero =>
    let V := gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L
    let Z (N : ℤ) := logNormalized (gmt20NativeUVWeight Q packet7C3UVProfile c packet7Gaussian g L N)
    exact algHom_invariant_of_coord_tendsto (nativeChiralReflectionAction hc hL) V Z
      (fun S => (H D hcK L hL hSide g hg' S).1)
      ((eventually_le_nativeUVRadius c).mono fun N hN =>
        nativeUVLog_chiralReflection Q packet7C3UVProfile hc hL packet7Gaussian g N hN)
  | succ j ih =>
    exact nativePotential_succ_invariant_of_momentumAction Q packet7C3UVProfile nativeChiralReflection
      (nativeChiralReflection_mem_irModes hc hL) nativeChiralitySwap (fun _ => 1)
      (fun n w => by rw [one_mul, native_dispersion_chiralReflection])
      (fun j z a => by rw [one_mul, nativeShellCovariance_chiralReflection Q hc hL j z a])
      packet7Gaussian g j ih

/-- At every receiving depth on a common complex disc the four prepared
slope components are determined by the plus second slope. -/
theorem selectedNativePreparedGrad_eq
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      ∀ (L : ℝ), 0 < L → 1 ≤ (c/2)*L → 2 * Real.pi / c ≤ L →
        ∀ (j : ℕ) (w : ℤˣ), let z := nativeStepRatio D g j
          let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g j L
          let G := (finiteLocalValues c L (gmt20NativeShellInput Q c L z V)).grad
          G w = (-Complex.I * (G 1).2, ((w : ℤ) : ℂ) * (G 1).2) := by
  obtain ⟨dR, hdR, HR⟩ := nativeSelectedPotential_quarterTurn P
  obtain ⟨dF, hdF, HF⟩ := nativeSelectedPotential_chiralReflection P
  refine ⟨min dR dF, lt_min hdR hdF, ?_⟩
  intro i g hg D Q c L hL hside hsize j w z V G
  have hhalf : 0 < c/2 := (packet7C3_selectedTopCarrier D).1
  have hc : 0 < c := by linarith only [hhalf]
  have hrot := HR i g (hg.trans_le (min_le_left _ _)) L hL hside j
  have href := HF i g (hg.trans_le (min_le_right _ _)) L hL hside j
  have hrot' (w : ℤˣ) (n : ℤ × ℤ) :
      twoPointKernel c L V (nativeQuarterTurn n) w =
        (Complex.I * ((w : ℤ) : ℂ)) * twoPointKernel c L V n w :=
    twoPointKernel_eq_phase_of_momentumAction nativeQuarterTurnPerm
      (nativeQuarterTurn_mem_irModes hc hL) (Equiv.refl ℤˣ)
      (fun w => Complex.I * ((w : ℤ) : ℂ)) V hrot n w
  have href' (n : ℤ × ℤ) :
      twoPointKernel c L V (n.1,-n.2-1) (-1) = twoPointKernel c L V n 1 := by
    change twoPointKernel c L V (nativeChiralReflection n) (nativeChiralitySwap 1) = _
    simpa only [one_mul] using twoPointKernel_eq_phase_of_momentumAction nativeChiralReflection
      (nativeChiralReflection_mem_irModes hc hL) nativeChiralitySwap (fun _ => 1) V href n 1
  exact nativeShellInput_finiteGrad_eq_of_momentumSymmetries Q hc hL hsize z V hrot' href' w

/-- At the restart and the first successor, both chiral gradients after
native kinetic subtraction converge to zero on the same complex disc. -/
theorem selectedNativeFirstTwoInputs_preparedGrad_tendsto_zero
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      ∀ j ≤ 1, ∀ w : ℤˣ, let z := nativeStepRatio D g j
        Tendsto (fun L : ℝ => (finiteLocalValues c L (gmt20NativeShellInput Q c L z
          (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g j L))).grad w)
          atTop (𝓝 (0, 0)) := by
  obtain ⟨dF, hdF, HF⟩ := selectedNativePreparedGrad_eq P
  obtain ⟨dG, hdG, HG⟩ := selectedNativeFirstTwoInputs_preparedGradPlus_tendsto_zero P
  refine ⟨min dF dG, lt_min hdF hdG, ?_⟩
  intro i g hg D Q c j hj w z
  have hgF := hg.trans_le (min_le_left _ _)
  have hgG := hg.trans_le (min_le_right _ _)
  let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g j
  let G (L : ℝ) := (finiteLocalValues c L (gmt20NativeShellInput Q c L z (V L))).grad
  have hG : Tendsto (fun L => G L 1) atTop (𝓝 (0, 0)) := HG i g hgG j hj
  have h₂ : Tendsto (fun L => (G L 1).2) atTop (𝓝 0) := continuous_snd.continuousAt.tendsto.comp hG
  have hhalf : 0 < c/2 := (packet7C3_selectedTopCarrier D).1
  have hv : ∀ᶠ L in atTop, (-Complex.I * (G L 1).2, ((w : ℤ) : ℂ) * (G L 1).2) = G L w := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (c/2)⁻¹,
      eventually_ge_atTop (2 * Real.pi / c)] with L hL hside hsize
    have hside' : 1 ≤ (c/2)*L := by rwa [← div_le_iff₀' hhalf, one_div]
    exact (HF i g hgF L hL hside' hsize j w).symm
  have h₁ := (h₂.const_mul (-Complex.I)).prodMk_nhds (h₂.const_mul (((w : ℤ) : ℂ)))
  simpa only [mul_zero] using h₁.congr' hv

end TiltedIsing.Impl.Reference.Packet7R1
