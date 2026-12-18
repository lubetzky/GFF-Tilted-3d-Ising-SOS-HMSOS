-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularCanonicalDensity
import all TiltedIsing.Impl.Reference.C3AnnularCanonicalDensity
import all TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import all TiltedIsing.Impl.Reference.GMT20UVVertexComparison
import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian

/-! # The canonical interaction on the transported C.3 carrier -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- The interaction multiplier before the change of units is the
Fourier coefficient of the width-`s` Gaussian at period `s*L`. -/
theorem packet7C3_gaussianTransfer_eq_widthTorus (P : GMT20Parameters)
    (s L : ℝ) (hs : 0 < s) (hL : 0 < L) [Fact (0 < s*L)] (p : ℤ × ℤ) :
    gmt20NativeUVTransfer packet7Gaussian L p =
      referenceUV_potentialFourier (s*L) (nativeUVTorusPotential (s*L) s (mul_pos hs hL) hs) p := by
  have hpot :
      nativeUVTorusPotential (s*L) s (mul_pos hs hL) hs = referencePlanar_widthTorusPotential L s hL hs := by
    funext z
    rcases z with ⟨z₁, z₂⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep z₂
    change (nativeUVTorusPotential (s*L) s (mul_pos hs hL) hs ∘ referenceUV_toSquareTorus (s*L)) (x,y) = _
    rw [nativeUVTorusPotential_lift]
    exact (congrFun (referencePlanar_widthTorusPotential_lift L s hL hs) (x,y)).symm
  rw [hpot, referencePlanar_widthTorusPotential_fourier L s hL hs]
  haveI oldPeriod : Fact (0 < 1 * L) := ⟨mul_pos zero_lt_one hL⟩
  have H := gmt20NativeUVWidthGaussian_transfer_eq_torus P 1 L zero_lt_one hL p
  rw [referencePlanar_widthTorusPotential_fourier L 1 hL zero_lt_one] at H
  simpa only [packet7Gaussian, one_mul] using H

private theorem sum_image_of_vanishes {S R V : Type*} [Fintype S] [Fintype R] [AddCommMonoid V]
    (e : S ↪ R) (F : R → V) (h : ∀ r, (¬ ∃ s, e s = r) → F r = 0) :
    ∑ s, F (e s) = ∑ r, F r := by
  classical
  rw [← Finset.sum_image (f := F) (fun i _ j _ h => e.injective h)]
  exact Finset.sum_subset (Finset.subset_univ _) fun r _ hr =>
    h r (fun ⟨s, hs⟩ => hr (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩))

/-- The native quartic equals the masked canonical Fourier interaction
with the transported width, coupling (g / Δ), and the original signed
quartic order. Its exact cutoff enters through the same mask as the two
point densities. -/
theorem packet7C3_bareVertex_eq_maskedTorusInteraction
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2)
    (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2)*L)]
    (top : NativeUVC3TopDilation) (M : ℕ)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((M : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top M n)
    (g : ℂ) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let N : ℤ := (M : ℤ)+k+1
    let T := s*L
    let hT := mul_pos hs hL
    let b := gmt20NativeUVRadius N
    let m := irDim b L
    let E := referenceDensityTorusFieldModeEquiv T hT (M+1)
    let e := ((irEquiv b L).symm.toEmbedding.trans
      (packet7C3_uvMode_topEmbedding s L hs hL k hk M)).trans E.toEmbedding
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let keep i := nativeUVC3TopCutoff T top M (referenceDensityTorusDecode T hT (M+1) i).2.val ≠ 0
    ExteriorAlgebra.map (packet7C3SignedFieldEmbedding e a)
      (gmt20NativeUVBareColourMap m (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N)) =
      ExteriorAlgebra.map (packet7C3FourierMask keep)
        (referenceDensityTorusInteraction T hT (M+1) (g / (P.discriminant : ℂ))
          (referenceUV_potentialFourier T (nativeUVTorusPotential T s hT hs))) := by
  intro s P N T hT b m E e a keep
  let R := ReferenceDensityRetainedMode T hT (M+1)
  let S := irModes b L
  let toR : ↥S ↪ R := ⟨fun n => ⟨n.val, packet7C3_uvMode_mem_topCarrier s L hs hL k hk M n.val n.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun z : R => z.val) h)⟩
  let F := (ExteriorAlgebra.map (packet7C3SignedFieldEmbedding e a)).comp (gmt20NativeUVBareColourMap m)
  let mask := ExteriorAlgebra.map (packet7C3FourierMask keep)
  let B (p : Bool) (n : ℤ × ℤ) (w : ℤˣ) :=
    if packet7C3UVProfile.cutoff P L N n = 0 then 0 else phiMode b L p n w
  let Y (p χ : Bool) (n : R) := mask (if p then psiW (E (χ,n)) else psiB (E (χ,n)))
  let v := referenceUV_potentialFourier T (nativeUVTorusPotential T s hT hs)
  have hMask (p : Bool) (w : ℤˣ) (n : ↥S) :
      F (B p n.val w) = (if p then a else -a) • Y p (decide (w = 1)) (toR n) := by
    have hkeep : keep (E (decide (w = 1), toR n)) ↔ nativeUVC3TopCutoff T top M n.val ≠ 0 := by
      simp only [keep, E, referenceDensityTorusDecode, Equiv.symm_apply_apply]
      rfl
    have hχ : packet7C3UVProfile.cutoff P L N n.val = nativeUVC3TopCutoff T top M n.val :=
      (packet7C3_uvCutoff_eq G L N n.val).trans (htop n.val)
    simp only [B, hχ, Y, mask, fourierMask_psi]
    by_cases hi : nativeUVC3TopCutoff T top M n.val = 0
    · rw [ite_eq_left hi, map_zero, ite_eq_right (fun hz => hkeep.mp hz hi), smul_zero]
    · rw [ite_eq_right hi, ite_eq_left (hkeep.mpr hi)]
      have hn : n.val ∈ irModes b L := n.property
      simp only [phiMode, dite_eq_left hn, F, AlgHom.comp_apply]
      rw [signed_bare_point_mode]
      have he : e (irEquiv b L (⟨n.val, hn⟩, w)) = E (decide (w = 1), toR n) := by
        simp only [e, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply,
          packet7C3_uvMode_topEmbedding]
        rfl
      rw [he]
  have hInactive (n : R) (hn : ¬ ∃ i, toR i = n) (p χ : Bool) : Y p χ n = 0 := by
    have hχ : nativeUVC3TopCutoff T top M n.val = 0 := by
      by_contra ha
      have hm : n.val ∈ S := packet7C3ActiveTopMode_mem_native G L hL N top M htop n.val ha
      exact hn ⟨⟨n.val, hm⟩, Subtype.ext rfl⟩
    have hkeep : ¬ keep (E (χ,n)) := by
      simp only [keep, E, referenceDensityTorusDecode, Equiv.symm_apply_apply, hχ, not_not]
    simp only [Y, mask, fourierMask_psi, ite_eq_right hkeep]
  let q (j d k l : R) := if l.val = j.val - d.val + k.val then
    v (d.val - j.val) • (Y true true j * Y false true d * Y true false k * Y false false l) else 0
  have hsum : (∑ j : ↥S, ∑ d : ↥S, ∑ k : ↥S, ∑ l : ↥S, q (toR j) (toR d) (toR k) (toR l)) =
      ∑ j : R, ∑ d : R, ∑ k : R, ∑ l : R, q j d k l := by
    have hl (j d k : R) : ∑ l : ↥S, q j d k (toR l) = ∑ l : R, q j d k l :=
      sum_image_of_vanishes toR (q j d k) fun l h => by simp [q, hInactive l h]
    have hk' (j d : R) : (∑ k : ↥S, ∑ l : R, q j d (toR k) l) = ∑ k : R, ∑ l : R, q j d k l :=
      sum_image_of_vanishes toR (fun k : R => ∑ l : R, q j d k l) fun k h => by simp [q, hInactive k h]
    have hd (j : R) : (∑ d : ↥S, ∑ k : R, ∑ l : R, q j (toR d) k l) = ∑ d : R, ∑ k : R, ∑ l : R, q j d k l :=
      sum_image_of_vanishes toR (fun d : R => ∑ k : R, ∑ l : R, q j d k l) fun d h => by simp [q, hInactive d h]
    simp_rw [hl, hk', hd]
    exact sum_image_of_vanishes toR (fun j : R => ∑ d : R, ∑ k : R, ∑ l : R, q j d k l)
      fun j h => by simp [q, hInactive j h]
  have hFourier (j d : ℤ × ℤ) :
      packet7Gaussian.fourier (adaptedMode L j - adaptedMode L d) = v (d - j) :=
    (nativeUVTransfer_diff packet7Gaussian L j d).trans
      (packet7C3_gaussianTransfer_eq_widthTorus P s L hs hL _)
  have hcharge (j d k : ↥S) :
      F (B false (j.val - d.val + k.val) (-1)) =
        ∑ l : ↥S, if l.val = j.val - d.val + k.val then F (B false l.val (-1)) else 0 := by
    let x := j.val - d.val + k.val
    by_cases hx : x ∈ S
    · let l : ↥S := ⟨x, hx⟩
      rw [Finset.sum_eq_single l]
      · rw [ite_eq_left rfl]
      · intro l' _ h
        exact ite_eq_right (fun h' => h (Subtype.ext h'))
      · simp
    · have hzero : B false x (-1) = 0 := by
        simp only [B, phiMode, dite_eq_right (show x ∉ irModes b L from hx), ite_self]
      change F (B false x (-1)) = ∑ l : ↥S, if l.val = x then F (B false l.val (-1)) else 0
      rw [hzero, map_zero]
      symm
      refine Finset.sum_eq_zero fun l _ => ite_eq_right ?_
      exact fun h : l.val = x => hx (h ▸ l.property)
  have hΔ : (P.sqrtDisc : ℂ)^2 = (P.discriminant : ℂ) := by
    rw [← Complex.ofReal_pow, sqrtDisc_sq]
  have hcoef : g / (L : ℂ)^6 * (a * (-a))^2 =
      (g / (P.discriminant : ℂ)) / (T : ℂ)^6 := by
    rw [← hΔ]
    exact packet7C3_quartic_modeFactor s L P.sqrtDisc hs hL P.sqrtDisc_pos g
  change F (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N) = _
  rw [canonicalInteraction_eq_retainedSum T hT (M+1) _ v]
  have hcanon (j d k l : R) :
      mask (if l.val = j.val - d.val + k.val then
        v (d.val - j.val) • (pair (E (true, d)) (E (true, j)) * pair (E (false, l)) (E (false, k))) else 0) =
          q j d k l := by
    unfold q
    split_ifs
    · rw [← psiW_mul_psiB_mul_psiW_mul_psiB]
      simp only [mask, Y, map_mul, map_smul, ite_true, Bool.false_eq_true, ite_false]
    · exact map_zero _
  let term (j d k l : R) :=
    if l.val = j.val - d.val + k.val then
      v (d.val - j.val) • (pair (E (true, d)) (E (true, j)) * pair (E (false, l)) (E (false, k))) else 0
  change _ = mask ((g / (P.discriminant : ℂ) / (T : ℂ)^6) •
    ∑ j : R, ∑ d : R, ∑ k : R, ∑ l : R, term j d k l)
  simp only [map_smul, map_sum]
  have hcanonSum :
      (∑ j : R, ∑ d : R, ∑ k : R, ∑ l : R, mask (term j d k l)) =
        ∑ j : R, ∑ d : R, ∑ k : R, ∑ l : R, q j d k l :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hcanon j d k l
  rw [hcanonSum, ← hsum]
  simp only [gmt20NativeUVVertex, map_smul, map_sum, map_mul, hFourier]
  change (g / (L : ℂ)^6) • ∑ j ∈ S, ∑ d ∈ S, ∑ k ∈ S, v (d-j) •
    (F (B true j 1) * F (B false d 1) * F (B true k (-1)) * F (B false (j-d+k) (-1))) = _
  simp_rw [← Finset.sum_coe_sort S, hcharge]
  simp only [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  unfold q
  change _ = (g / (P.discriminant : ℂ) / (T : ℂ)^6) •
    (if l.val = j.val - d.val + k.val then _ else 0)
  split_ifs
  · simp only [hMask, show decide ((-1 : ℤˣ) = 1) = false by decide, ite_true,
      Bool.false_eq_true, ite_false, smul_mul_smul_comm, smul_smul]
    congr 1
    rw [← hcoef, show (toR d).val = d.val from rfl, show (toR j).val = j.val from rfl]
    ring
  · simp

end TiltedIsing.Impl.Reference
