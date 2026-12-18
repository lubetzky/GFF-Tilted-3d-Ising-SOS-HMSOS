-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticQuarterTurnShell
import all TiltedIsing.Impl.Reference.C3QuarticPhaseModes
import all TiltedIsing.Impl.Reference.GMT17PureLocalInversion
import all TiltedIsing.Impl.Reference.C3QuarticPreparedQuarterTurn
import all TiltedIsing.Impl.Reference.C3QuarticQuarterTurnShell
import all TiltedIsing.Impl.Reference.C3QuarticBareReadout
import all TiltedIsing.Impl.Reference.GMT20UVFourierProbes
import TiltedIsing.Impl.Reference.C3QuarticRealityGeometry
import Mathlib.Tactic

/-! # Quarter-turn invariance of the finite UV restart -/

public section

namespace TiltedIsing.Impl.Reference

open TwoBlock GMT20Parameters TiltedIsing.Impl.RG MeasureTheory

private theorem quarterTurn_balance (a d k : ℤ × ℤ) :
    referenceDensityQuarterTurn (a-d+k) =
      referenceDensityQuarterTurn a - referenceDensityQuarterTurn d + referenceDensityQuarterTurn k := by
  apply Prod.ext <;> simp [referenceDensityQuarterTurn] <;> ring

private theorem quarterTurn_cutoff (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    (L : ℝ) (N : ℤ) (n : ℤ × ℤ) :
    χ.cutoff P L N (referenceDensityQuarterTurn n) = χ.cutoff P L N n := by
  simp only [GMT20NativeUVProfile.cutoff, chartInv_modeMomentum, adaptedMode_quarterTurn_norm]

private theorem quarterTurn_fourier (V : GMT20NativePotential) (q : ℝ × ℝ) :
    V.fourier (-q.2,q.1) = V.fourier q := by
  let e := (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).trans
    ((MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ))
  have he : MeasurePreserving e :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure ℝ))).comp Measure.measurePreserving_swap
  unfold GMT20NativePotential.fourier
  rw [← he.integral_comp' (f := e)]
  apply integral_congr_ae
  filter_upwards [] with x
  have hx : e x = (-x.2,x.1) := rfl
  have hV : V.toFun (e x) = V.toFun x := V.radial _ _ (by rw [hx]; simp [planeNorm, add_comm])
  have hd : dot (-q.2,q.1) (e x) = dot q x := by rw [hx]; simp [dot, add_comm]
  rw [hV, hd]

private theorem quarterTurn_uvVertex (P : GMT20Parameters)
    (χ : GMT20NativeUVProfile) (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (hL : 0 < L) (N : ℤ) :
    let b := gmt20NativeUVRadius N
    let hb : 0 < b := by unfold b gmt20NativeUVRadius; positivity
    packet7C3QuarterTurnMap hb hL (gmt20NativeUVVertex P χ v g L N) =
      gmt20NativeUVVertex P χ v g L N := by
  classical
  intro b hb
  let Q := packet7C3QuarterTurnMap hb hL
  let R := referenceDensityQuarterTurn
  let S := irModes b L
  let F (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) := if χ.cutoff P L N n = 0 then 0 else phiMode b L p n w
  have hF (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :
      Q (F p n w) = (if p then Complex.I * ((w : ℤ) : ℂ) else 1) • F p (R n) w := by
    by_cases h : χ.cutoff P L N n = 0
    · simp only [F, R, quarterTurn_cutoff, h, ite_true, map_zero, smul_zero]
    · simp only [F, R, quarterTurn_cutoff, h, ite_false]
      exact packet7C3QuarterTurnMap_phiMode hb hL p n w
  have hv (a d : ℤ × ℤ) :
      v.fourier (adaptedMode L (R a) - adaptedMode L (R d)) =
        v.fourier (adaptedMode L a - adaptedMode L d) := by
    simp only [R, adaptedMode_quarterTurn]
    rw [← quarterTurn_fourier v (adaptedMode L a - adaptedMode L d)]
    congr 1
    apply Prod.ext <;> simp <;> ring
  let T (a d k : ℤ × ℤ) := v.fourier (adaptedMode L a - adaptedMode L d) •
    (F true a 1 * F false d 1 * F true k (-1) * F false (a-d+k) (-1))
  have phase : Complex.I * (-1 : ℂ) * Complex.I = 1 := by
    rw [show Complex.I * (-1 : ℂ) * Complex.I = -(Complex.I ^ 2) by ring,
      Complex.I_sq, neg_neg]
  have hT (a d k : ℤ × ℤ) : Q (T a d k) = T (R a) (R d) (R k) := by
    simp only [T, map_smul, map_mul, hF, ite_true, Bool.false_eq_true, ite_false, one_smul,
      Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, mul_one,
      smul_mul_assoc, mul_smul_comm, smul_smul, phase, mul_one, R, quarterTurn_balance, hv]
  change Q ((g / (L : ℂ)^6) • ∑ a ∈ S, ∑ d ∈ S, ∑ k ∈ S, T a d k) =
    (g / (L : ℂ)^6) • ∑ a ∈ S, ∑ d ∈ S, ∑ k ∈ S, T a d k
  simp only [map_smul, map_sum, hT]
  apply congrArg ((g / (L : ℂ)^6) • ·)
  rw [packet7C3QuarterTurn_sum_modes hb hL (fun a => ∑ d ∈ S, ∑ k ∈ S, T a (R d) (R k))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [packet7C3QuarterTurn_sum_modes hb hL (fun d => ∑ k ∈ S, T a d (R k))]
  exact Finset.sum_congr rfl fun d _ => packet7C3QuarterTurn_sum_modes hb hL (T a d)

private theorem quarterTurn_restrict {b c L : ℝ} (hb : 0 < b) (hc : 0 < c) (hL : 0 < L)
    (hcb : irModes c L ⊆ irModes b L) (V : Alg (irDim b L)) :
    packet7C3QuarterTurnMap hc hL (gmt20NativeRestrictModes b c L V) =
      gmt20NativeRestrictModes b c L (packet7C3QuarterTurnMap hb hL V) := by
  change ((packet7C3QuarterTurnMap hc hL).comp (gmt20NativeRestrictModes b c L)) V =
    ((gmt20NativeRestrictModes b c L).comp (packet7C3QuarterTurnMap hb hL)) V
  apply congrArg (fun f : Alg (irDim b L) →ₐ[ℂ] Alg (irDim c L) => f V)
  apply ExteriorAlgebra.hom_ext
  apply (Pi.basisFun ℂ (Fin (4 * irDim b L))).ext
  intro i
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, Pi.basisFun_apply]
  change packet7C3QuarterTurnMap hc hL (gmt20NativeRestrictModes b c L (gen i)) =
    gmt20NativeRestrictModes b c L (packet7C3QuarterTurnMap hb hL (gen i))
  obtain ⟨a,p,rfl⟩ | ⟨a,p,rfl⟩ := phi_or_xi i
  · let u := (irEquiv b L).symm a
    have hφ : gen (phiIdx a p) = phiMode b L p u.1.val u.2 := by
      rw [phiMode, dite_eq_left u.1.property]
      change phi p a = phi p (irEquiv b L u)
      rw [show irEquiv b L u = a from (irEquiv b L).apply_symm_apply a]
    simp only [hφ, restrictModes_phiMode b c L hcb, packet7C3QuarterTurnMap_phiMode, map_smul]
  · have hx (a' : Fin (irDim b L)) :
        gmt20NativeRestrictModes b c L (gen (xiIdx a' p)) = 0 := by
      rw [← packet7C3UVRetainedGenerator_map, gen, ExteriorAlgebra.map_apply_ι,
        packet7C3UVRetainedGenerator, nativeUVRestrictGen, single_eq_basisFun,
        Module.Basis.constr_basis, dite_eq_right]
      · exact map_zero _
      · change ¬ 2*irDim b L+2*a'.val+(if p then 1 else 0) < 2*irDim b L
        omega
    rw [hx, map_zero]
    unfold packet7C3QuarterTurnMap
    change 0 = gmt20NativeRestrictModes b c L (phaseModeMap _ _ (gen (fieldIndex (true,a,p))))
    rw [phaseModeMap_gen, map_smul, show ∀ j : Fin (irDim b L),
      fieldIndex (true,j,p) = xiIdx j p from fun _ => rfl, hx, smul_zero]

/-- The finite UV weight is invariant under the same quarter-turn as
the absorbed shells, including restriction to the retained carrier. -/
theorem packet7C3QuarterTurnMap_uvWeight (P : GMT20Parameters) (χ : GMT20NativeUVProfile)
    {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (v : GMT20NativePotential) (g : ℂ) (N : ℤ)
    (hcb : irModes c L ⊆ irModes (gmt20NativeUVRadius N) L) :
    packet7C3QuarterTurnMap hc hL (gmt20NativeUVWeight P χ c v g L N) =
      gmt20NativeUVWeight P χ c v g L N := by
  let b := gmt20NativeUVRadius N
  have hb : 0 < b := by unfold b gmt20NativeUVRadius; positivity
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
  unfold gmt20NativeUVWeight
  rw [quarterTurn_restrict hb hc hL hcb]
  change gmt20NativeRestrictModes b c L (phaseModeMap e ω (partialWick C _)) = _
  rw [phaseModeMap_partialWick_of_covariance _ _ _ _ hC, phaseModeMap_expTrunc, phaseModeMap_substitute]
  exact congrArg (fun U => gmt20NativeRestrictModes b c L (partialWick C (expTrunc (substitute U))))
    (quarterTurn_uvVertex P χ v g L hL N)

end TiltedIsing.Impl.Reference
