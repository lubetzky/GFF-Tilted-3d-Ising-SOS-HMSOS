-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20UVBandComparison
public import TiltedIsing.Impl.Reference.GMT17PureLocalProbeBridge
import TiltedIsing.Impl.RG.SharpTwoEdgeWardCarrierQuartic
import Mathlib.Tactic

/-!
# The finite native UV vertex in the canonical density convention

GMT20 (4.7) and (4.11). The antiperiodic half-shifts cancel at the transfer
momentum. Each native plus-minus bilinear changes order in the canonical
density and takes one minus sign from the field map. Together these give
the positive quartic coupling `g / Δ`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open MeasureTheory

/-- The sampled transfer multiplier, in periodic Fourier coordinates. -/
noncomputable def gmt20NativeUVTransfer (v : GMT20NativePotential) (L : ℝ)
    (p : ℤ × ℤ) : ℂ :=
  v.fourier ((2 * Real.pi / L) • ((p.1 : ℝ), (p.2 : ℝ)))

private theorem nativePotential_fourier_neg (v : GMT20NativePotential) (q : ℝ × ℝ) :
    v.fourier (-q) = v.fourier q := by
  unfold GMT20NativePotential.fourier
  rw [← integral_neg_eq_self (f := fun x : ℝ × ℝ =>
    (v.toFun x : ℂ) * Complex.exp (-Complex.I * (dot (-q) x : ℂ))) volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hv : v.toFun (-x) = v.toFun x :=
    v.radial _ _ (by simp [planeNorm, Prod.fst_neg, Prod.snd_neg])
  have hdot : dot (-q) (-x) = dot q x := by
    simp [dot, Prod.fst_neg, Prod.snd_neg]
  dsimp only
  rw [hv, hdot]

private theorem nativeUVTransfer_diff (v : GMT20NativePotential) (L : ℝ)
    (a d : ℤ × ℤ) :
    v.fourier (adaptedMode L a - adaptedMode L d) =
      gmt20NativeUVTransfer v L (d - a) := by
  have h : adaptedMode L a - adaptedMode L d =
      -((2 * Real.pi / L) • (((d - a).1 : ℝ), ((d - a).2 : ℝ))) := by
    ext <;> simp [adaptedMode, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_neg, Prod.snd_neg] <;> ring
  rw [h, nativePotential_fourier_neg]
  rfl

/-- The bare native potential has only external generators. Read them in
black-white order by taking the integrated component of the field addition. -/
noncomputable def gmt20NativeUVBareColourMap (m : ℕ) : Alg m →ₐ[ℂ] Algebra m :=
  ExteriorAlgebra.map (xiGen.comp shiftGen)

private theorem bareColourMap_phi {m : ℕ} (p : Bool) (i : Fin m) :
    gmt20NativeUVBareColourMap m (phi p i) = (if p then psiW i else psiB i) := by
  change ExteriorAlgebra.map (xiGen.comp shiftGen)
    (ExteriorAlgebra.ι ℂ (Pi.single (phiIdx i p) 1)) = _
  rw [ExteriorAlgebra.map_apply_ι, LinearMap.comp_apply]
  have h := congrArg Prod.fst (split_shift_phiIdx i p)
  change xiGen (shiftGen (Pi.single (phiIdx i p) 1)) = _ at h
  rw [h]
  cases p <;> rfl

private theorem signedField_bare_mode (P : GMT20Parameters)
    (L : ℝ) (hL : 0 < L) (N : ℕ)
    (p w : Bool) (n : ReferenceDensityRetainedMode L hL N) :
    let a := ((Real.sqrt P.sqrtDisc : ℝ) : ℂ)⁻¹
    let e := referenceDensityTorusFieldModeEquiv L hL N
    let b := gmt20NativeUVRadius N
    ExteriorAlgebra.map (gmt20NativeUVSignedFieldMap P L hL N)
      (gmt20NativeUVBareColourMap (irDim b L) (phiMode b L p n.val (if w then 1 else -1))) =
      if p then a • psiW (e (w, n)) else -a • psiB (e (w, n)) := by
  classical
  intro a e b
  let E := gmt20NativeUVModeEquiv L hL N
  let En := irEquiv b L
  have hn : n.val ∈ irModes b L :=
    (mem_gmt20NativeUVModes_iff_cutoff_ne_zero hL N n.val).mpr n.property
  have hE : E (⟨n.val, hn⟩, if w then 1 else -1) = (w, n) := by
    cases w <;> refine Prod.ext ?_ (Subtype.ext rfl) <;> norm_num [E, gmt20NativeUVModeEquiv]
  have he : (((irEquiv (gmt20NativeUVRadius N) L).symm.trans
      (gmt20NativeUVModeEquiv L hL N)).trans (referenceDensityTorusFieldModeEquiv L hL N))
      (En (⟨n.val, hn⟩, if w then 1 else -1)) = e (w, n) := by
    change ((En.symm.trans E).trans e) (En (⟨n.val, hn⟩, if w then 1 else -1)) = _
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, hE]
  rw [phiMode, dite_eq_left hn, bareColourMap_phi]
  cases p <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · change ExteriorAlgebra.map (gmt20NativeUVSignedFieldMap P L hL N)
      (ExteriorAlgebra.ι ℂ (blackVector (En (⟨n.val, hn⟩, if w then 1 else -1)))) = _
    rw [ExteriorAlgebra.map_apply_ι, gmt20NativeUVSignedFieldMap,
      firstStepGaussianLinearGeneratorMap_black]
    simp only [he, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_smul]
    rfl
  · change ExteriorAlgebra.map (gmt20NativeUVSignedFieldMap P L hL N)
      (ExteriorAlgebra.ι ℂ (whiteVector (En (⟨n.val, hn⟩, if w then 1 else -1)))) = _
    rw [ExteriorAlgebra.map_apply_ι, gmt20NativeUVSignedFieldMap,
      firstStepGaussianLinearGeneratorMap_white]
    simp only [he, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_smul]
    rfl

private theorem sum_nativeModes_eq_sum_retained (L : ℝ) (hL : 0 < L) (N : ℕ)
    {A : Type*} [AddCommMonoid A] (f : (ℤ × ℤ) → A) :
    ∑ k ∈ irModes (gmt20NativeUVRadius N) L, f k =
      ∑ k : ReferenceDensityRetainedMode L hL N, f k.val := by
  rw [← Finset.sum_coe_sort]
  let e : {n // n ∈ irModes (gmt20NativeUVRadius N) L} ≃ ReferenceDensityRetainedMode L hL N :=
    Equiv.subtypeEquivRight (mem_gmt20NativeUVModes_iff_cutoff_ne_zero hL N)
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem sum_retained_at (L : ℝ) (hL : 0 < L) (N : ℕ)
    {A : Type*} [AddCommMonoid A] (F : (ℤ × ℤ) → A) (x : ℤ × ℤ)
    (hF : x ∉ referenceDensityRetainedModeSet L N → F x = 0) :
    F x = ∑ l : ReferenceDensityRetainedMode L hL N, if l.val = x then F l.val else 0 := by
  classical
  by_cases hx : x ∈ referenceDensityRetainedModeSet L N
  · let l : ReferenceDensityRetainedMode L hL N := ⟨x, hx⟩
    rw [Finset.sum_eq_single l]
    · rw [if_pos rfl]
    · intro i _ hi
      exact if_neg (fun he => hi (Subtype.ext he))
    · simp
  · rw [hF hx]
    symm
    apply Finset.sum_eq_zero
    intro i _
    apply if_neg
    intro (h : i.val = x)
    exact hx (h ▸ i.property)

private theorem nativeVertex_eq_retainedSum (P : GMT20Parameters) (v : GMT20NativePotential)
    (g : ℂ) (L : ℝ) (hL : 0 < L) (N : ℕ) :
    let b := gmt20NativeUVRadius N
    let R := ReferenceDensityRetainedMode L hL N
    gmt20NativeUVVertex P gmt20ProjectNativeUVProfile v g L N =
      (g / (L : ℂ) ^ 6) • ∑ a : R, ∑ d : R, ∑ k : R, ∑ l : R,
        if (l.val : ℤ × ℤ) = a.val - d.val + k.val then
          gmt20NativeUVTransfer v L (d.val - a.val) •
            (phiMode b L true a.val 1 * phiMode b L false d.val 1 *
              phiMode b L true k.val (-1) * phiMode b L false l.val (-1))
        else 0 := by
  classical
  intro b R
  rw [gmt20NativeUVVertex_project_eq_modeSum P v g L hL N]
  let T (a d k l : ℤ × ℤ) :=
    gmt20NativeUVTransfer v L (d - a) •
      (phiMode b L true a 1 * phiMode b L false d 1 *
        phiMode b L true k (-1) * phiMode b L false l (-1))
  simp_rw [nativeUVTransfer_diff]
  change _ • (∑ a ∈ irModes b L, ∑ d ∈ irModes b L, ∑ k ∈ irModes b L,
    T a d k (a - d + k)) = _ • (∑ a : R, ∑ d : R, ∑ k : R, ∑ l : R,
      if l.val = a.val - d.val + k.val then T a.val d.val k.val l.val else 0)
  congr 1
  rw [sum_nativeModes_eq_sum_retained L hL N]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_nativeModes_eq_sum_retained L hL N]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [sum_nativeModes_eq_sum_retained L hL N]
  refine Finset.sum_congr rfl fun k _ => ?_
  apply sum_retained_at L hL N
  intro hx
  have hn : a.val - d.val + k.val ∉ irModes b L := fun h =>
    hx ((mem_gmt20NativeUVModes_iff_cutoff_ne_zero hL N _).mp h)
  simp only [T, phiMode, dite_eq_right hn, mul_zero, smul_zero]

private theorem canonicalInteraction_eq_retainedSum (L : ℝ) (hL : 0 < L) (N : ℕ)
    (u : ℂ) (vHat : (ℤ × ℤ) → ℂ) :
    let R := ReferenceDensityRetainedMode L hL N
    let e := referenceDensityTorusFieldModeEquiv L hL N
    referenceDensityTorusInteraction L hL N u vHat =
      (u / (L : ℂ) ^ 6) • ∑ a : R, ∑ d : R, ∑ k : R, ∑ l : R,
        if (l.val : ℤ × ℤ) = a.val - d.val + k.val then
          vHat (d.val - a.val) •
            (pair (e (true, d)) (e (true, a)) * pair (e (false, l)) (e (false, k)))
        else 0 := by
  classical
  intro R e
  let F (a c : R × R) :=
    if c.1.val - c.2.val = -(a.1.val - a.2.val) then
      (u / (L : ℂ) ^ 6 * vHat (a.1.val - a.2.val)) •
        (pair (e (true, a.1)) (e (true, a.2)) * pair (e (false, c.1)) (e (false, c.2)))
    else 0
  calc
    referenceDensityTorusInteraction L hL N u vHat = ∑ a : R × R, ∑ c : R × R, F a c := by
      unfold referenceDensityTorusInteraction
      simp only [referenceDensityTorusDensityFourier_mul]
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_smul]
      let p := a.1.val - a.2.val
      have hp : p ∈ referenceDensityTorusDifferenceSet L hL N :=
        Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
      rw [Finset.sum_eq_single p]
      · rw [if_pos rfl]
        unfold F
        change _ = ite (c.1.val - c.2.val = -p) _ _
        split_ifs
        · congr 1
          have hL0 : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
          field_simp
          rfl
        · simp
      · intro i _ hi
        rw [if_neg (Ne.symm hi), zero_mul, mul_zero]
      · exact fun h => (h hp).elim
    _ = ∑ a : R × R, ∑ c : R × R, F (a.2, a.1) (c.2, c.1) := by
      let swap := Equiv.prodComm R R
      calc
        _ = ∑ a : R × R, ∑ c : R × R, F (swap a) c :=
          (swap.sum_comp (fun a => ∑ c : R × R, F a c)).symm
        _ = _ := Finset.sum_congr rfl fun a _ => (swap.sum_comp (F (swap a))).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      unfold F
      have hc : (l.val : ℤ × ℤ) - k.val = -(d.val - a.val) ↔
          l.val = a.val - d.val + k.val := by rw [sub_eq_iff_eq_add, neg_sub]
      by_cases h : l.val = a.val - d.val + k.val
      · rw [if_pos (hc.mpr h), if_pos h, smul_smul]
      · rw [if_neg (fun h' => h (hc.mp h')), if_neg h, smul_zero]

/-- The actual native scale-zero UV vertex transported to the signed canonical
fields is the density interaction at the same period and cutoff, with its
coupling divided by the dressed discriminant. -/
theorem gmt20NativeUVVertex_eq_signedInteraction (P : GMT20Parameters)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) (hL : 0 < L) (N : ℕ) :
    ExteriorAlgebra.map (gmt20NativeUVSignedFieldMap P L hL N)
      (gmt20NativeUVBareColourMap (irDim (gmt20NativeUVRadius N) L)
        (gmt20NativeUVVertex P gmt20ProjectNativeUVProfile v g L N)) =
      referenceDensityTorusInteraction L hL N (g / (P.discriminant : ℂ))
        (gmt20NativeUVTransfer v L) := by
  classical
  rw [nativeVertex_eq_retainedSum P v g L hL N, canonicalInteraction_eq_retainedSum L hL N]
  simp only [map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  split_ifs
  · simp only [map_smul, map_mul]
    have ha' := signedField_bare_mode P L hL N true true a
    have hd' := signedField_bare_mode P L hL N false true d
    have hk' := signedField_bare_mode P L hL N true false k
    have hl' := signedField_bare_mode P L hL N false false l
    simp only [Bool.false_eq_true, ite_true, ite_false] at ha' hd' hk' hl'
    rw [ha', hd', hk', hl']
    simp only [ite_false, smul_mul_smul_comm, smul_smul]
    rw [GMT20Parameters.psiW_mul_psiB_mul_psiW_mul_psiB]
    congr 1
    have ha : (((Real.sqrt P.sqrtDisc : ℝ) : ℂ)⁻¹) ^ 4 = (P.discriminant : ℂ)⁻¹ := by
      rw [inv_pow, ← Complex.ofReal_pow, show Real.sqrt P.sqrtDisc ^ 4 = P.discriminant by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt P.sqrtDisc_pos.le, P.sqrtDisc_sq]]
    simp only [div_eq_mul_inv]
    rw [← ha]
    ring
  · simp

end TiltedIsing.Impl.Reference

