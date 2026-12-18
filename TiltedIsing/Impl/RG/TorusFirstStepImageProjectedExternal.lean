-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
public import TiltedIsing.Impl.RG.TorusFirstStepImageExternalLines
public import TiltedIsing.Impl.RG.TorusFirstTreesActualCommonPiece
import TiltedIsing.Impl.RG.TorusFirstTreesPlanarWordComparison
import Mathlib.Tactic

/-! # Images of the external lines on projected canonical patches

The comparison of `lem:finite-size-source-kernels` at the first integration
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]) expands every torus line into its period images: "the
periodized propagator with character θ is the sum over the period lattice of
the planar propagator at the translated positions, multiplied by unit phases".
`TorusFirstStepImageProjectedImages.lean` does this for the fast lines. This
file does it for the external lines of the projected canonical patches, with the
images centred at a lift of the inputs and a lift of the output:
* `torusFirstStepProjectedExternalImage`: the images of one external entry
  (one slot, one output generator);
* `torusFirstStep_projectedExternal_images`: they are absolutely summable and
  sum to the actual transformed torus external entry;
* `torusFirstStep_projectedExternal_zeroImage`: on the regular class the zero
  image is the planar patch convolution vector of the lifted patches at the
  window generator of the lifted output, times an explicit unit phase
  (`torusFirstStepProjectedExternalPhase`) and the fixed planar output sign
  `torusFirstTreesPlanarOutputSign`. The white lines use that the canonical
  external kernel is even (`torusFirstTrees_canonicalExternalKernel_even`).
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The first colour block of a two-colour vector. -/
theorem firstTreeTwoColourVector_apply_lt {d : ℕ} (f g : Fin d → ℂ) (k : Fin (2 * d))
    (hk : k.val < d) : firstTreeTwoColourVector f g k = f ⟨k.val, hk⟩ := by
  unfold firstTreeTwoColourVector
  have h : Fin.cast (two_mul d) k = Fin.castAdd d ⟨k.val, hk⟩ := Fin.ext rfl
  rw [h, Fin.append_left]

/-- The second colour block of a two-colour vector. -/
theorem firstTreeTwoColourVector_apply_ge {d : ℕ} (f g : Fin d → ℂ) (k : Fin (2 * d))
    (hk : d ≤ k.val) :
    firstTreeTwoColourVector f g k = g ⟨k.val - d, by have := k.isLt; omega⟩ := by
  unfold firstTreeTwoColourVector
  have h : Fin.cast (two_mul d) k = Fin.natAdd d ⟨k.val - d, by have := k.isLt; omega⟩ :=
    Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd]; omega)
  rw [h, Fin.append_right]

/-- The images of one external entry of the projected canonical patches,
centred at the lifted inputs (`z v`) and at the lifted output `o`: a white slot
couples to a white output through the external kernel from the lifted white
site to the output, a transformed black slot couples to a black output through
its patch column of external kernels from the output to the lifted black sites. -/
@[expose] noncomputable def torusFirstStepProjectedExternalImage
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (rB rW : ℝ) {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (z : Fin (r + 1) → rgPeriodLattice T.basis)
    (x : FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (o : HexVertex) (γ : torusFirstStepModePeriodLattice T) : ℂ :=
  let S'' v := ((firstTreeCanonicalInputData L M (p v)).2.2).translate (z v).val
  let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
  let τ := torusFirstStepOrientationCharacter y
  let R := torusFirstStepModeCoordinates
  let f := firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) 0
  let pair (a b : HexCoord) := ((τ (R a))⁻¹ * τ (R b)) * (τ⁻¹ γ.val * f (R (a - b) + γ.val))
  if x.2 then (if o.2 = false then (rW : ℂ) * pair ((S'' x.1.1).white x.1.2) o.1 else 0)
  else (if o.2 = true then
    -(rB : ℂ) * ∑ l, K x.1.1 l x.1.2 * pair o.1 ((S'' x.1.1).black l) else 0)

/-- **The external images sum to the torus external entry.** For lifts `z v` of
the inputs and a lift `o` of the output generator `g`, the images of
`torusFirstStepProjectedExternalImage` are absolutely summable and sum to the
entry `(x, g)` of the actual transformed external vector of the projected
canonical patches. -/
theorem torusFirstStep_projectedExternal_images
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (rB rW : ℝ) {r d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (z : Fin (r + 1) → rgPeriodLattice T.basis)
    (x : FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (g : Fin (2 * d)) (o : HexVertex) (ho : quotientHex (rgPeriodLattice T.basis) o = out g) :
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let e := torusFirstTreesTransformExternal K
      (torusFirstTreesPhysicalExternalVector ST D y rB rW out)
    let image := torusFirstStepProjectedExternalImage T L M D y rB rW p hi z x o
    Summable (fun γ => ‖image γ‖) ∧ HasSum image (e x g) := by
  intro ST K e image
  obtain ⟨a, ha, hpair⟩ := torusFirstStep_externalPair_weightedImage_hasSum D
  let Γm := torusFirstStepModePeriodLattice T
  let τ := torusFirstStepOrientationCharacter y
  let R := torusFirstStepModeCoordinates
  let f := firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) 0
  let S'' v := ((firstTreeCanonicalInputData L M (p v)).2.2).translate (z v).val
  let pair (a b : HexCoord) (γ : Γm) :=
    ((τ (R a))⁻¹ * τ (R b)) * (τ⁻¹ γ.val * f (R (a - b) + γ.val))
  have hP (a b : HexCoord) : HasSum (pair a b)
      (torusFirstStepActualExternalQuotientValue (T := T) D y 0 (↑(R (a - b)) : HexCoord ⧸ Γm)) :=
    (hpair T y 0 a b).1
  have hPs (a b : HexCoord) : Summable (fun γ => ‖pair a b γ‖) := by
    have h := (hpair T y 0 a b).2.1
    refine h.of_nonneg_of_le (fun _ => norm_nonneg _) fun γ => ?_
    exact le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg ha.le (Real.sqrt_nonneg _)))
  -- the quotient positions of the lifted sites
  have hq (u : HexCoord) (w : rgPeriodLattice T.basis) :
      torusFirstStepModeQuotientEquiv T ((u + w.val : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis) =
        ((R u : HexCoord) : HexCoord ⧸ Γm) := by
    rw [quotientMk_add_period T u w, torusFirstStepModeQuotientEquiv_mk]
  have hout : (out g).1 = ((o.1 : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis) ∧
      (out g).2 = o.2 := by
    rw [← ho]; exact ⟨rfl, rfl⟩
  have hoq : torusFirstStepModeQuotientEquiv T (out g).1 = ((R o.1 : HexCoord) : HexCoord ⧸ Γm) := by
    rw [hout.1, torusFirstStepModeQuotientEquiv_mk]
  have hsub (a b : HexCoord) : (((R a : HexCoord) : HexCoord ⧸ Γm) - ((R b : HexCoord) : HexCoord ⧸ Γm)) =
      ((R (a - b) : HexCoord) : HexCoord ⧸ Γm) := by
    rw [← QuotientAddGroup.mk_sub, map_sub]
  rcases x with ⟨⟨v, i⟩, c⟩
  cases c with
  | true =>
      -- a white slot
      have hw : ((ST v).white i).val.1 =
          (((S'' v).white i : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis) :=
        (quotientMk_add_period T _ (z v)).symm
      by_cases hc : o.2 = false
      · have hval : e ((⟨v, i⟩, true)) g = (rW : ℂ) *
            torusFirstStepActualExternalQuotientValue (T := T) D y 0
              (↑(R ((S'' v).white i - o.1)) : HexCoord ⧸ Γm) := by
          change (if (out g).2 = false then (rW : ℂ) *
            torusFirstStepActualExternalQuotientValue (T := T) D y 0
              (torusFirstStepModeQuotientEquiv T ((ST v).white i).val.1 -
                torusFirstStepModeQuotientEquiv T (out g).1) else 0) = _
          rw [hout.2, ite_eq_left hc, hw, hoq, torusFirstStepModeQuotientEquiv_mk, hsub]
        have himg : image = fun γ => (rW : ℂ) * pair ((S'' v).white i) o.1 γ := by
          funext γ
          change (if o.2 = false then (rW : ℂ) * _ else 0) = _
          rw [ite_eq_left hc]
        rw [himg, hval]
        refine ⟨?_, (hP _ _).mul_left _⟩
        simpa only [norm_mul] using (hPs ((S'' v).white i) o.1).mul_left ‖(rW : ℂ)‖
      · have hval : e ((⟨v, i⟩, true)) g = 0 := by
          change (if (out g).2 = false then _ else 0) = 0
          rw [hout.2, ite_eq_right hc]
        have himg : image = fun _ => 0 := by
          funext γ
          change (if o.2 = false then _ else 0) = 0
          rw [ite_eq_right hc]
        rw [himg, hval]
        exact ⟨by simp, hasSum_zero⟩
  | false =>
      -- a transformed black slot
      have hb (l : Fin _) : ((ST v).black l).val.1 =
          (((S'' v).black l : HexCoord) : HexCoord ⧸ rgPeriodLattice T.basis) :=
        (quotientMk_add_period T _ (z v)).symm
      by_cases hc : o.2 = true
      · have hval : e ((⟨v, i⟩, false)) g = -(rB : ℂ) * ∑ l, K v l i *
            torusFirstStepActualExternalQuotientValue (T := T) D y 0
              (↑(R (o.1 - (S'' v).black l)) : HexCoord ⧸ Γm) := by
          change (∑ l, K v l i • torusFirstTreesPhysicalExternalVector ST D y rB rW out
            ((⟨v, l⟩, false))) g = _
          rw [Finset.sum_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          change K v l i * (if (out g).2 = true then -(rB : ℂ) *
            torusFirstStepActualExternalQuotientValue (T := T) D y 0
              (torusFirstStepModeQuotientEquiv T (out g).1 -
                torusFirstStepModeQuotientEquiv T ((ST v).black l).val.1) else 0) = _
          rw [hout.2, ite_eq_left hc, hb l, hoq, torusFirstStepModeQuotientEquiv_mk, hsub]
          ring
        have himg : image = fun γ => -(rB : ℂ) * ∑ l, K v l i * pair o.1 ((S'' v).black l) γ := by
          funext γ
          change (if o.2 = true then -(rB : ℂ) * _ else 0) = _
          rw [ite_eq_left hc]
        rw [himg, hval]
        have hsum : HasSum (fun γ => ∑ l, K v l i * pair o.1 ((S'' v).black l) γ)
            (∑ l, K v l i * torusFirstStepActualExternalQuotientValue (T := T) D y 0
              (↑(R (o.1 - (S'' v).black l)) : HexCoord ⧸ Γm)) :=
          hasSum_sum fun l _ => (hP _ _).mul_left _
        refine ⟨?_, hsum.mul_left _⟩
        have hs : Summable (fun γ => ∑ l, ‖K v l i‖ * ‖pair o.1 ((S'' v).black l) γ‖) :=
          summable_sum fun l _ => (hPs _ _).mul_left _
        refine (hs.mul_left ‖(rB : ℂ)‖).of_nonneg_of_le (fun _ => norm_nonneg _) fun γ => ?_
        rw [norm_mul, norm_neg]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
        exact le_of_eq (Finset.sum_congr rfl fun l _ => norm_mul _ _)
      · have hval : e ((⟨v, i⟩, false)) g = 0 := by
          change (∑ l, K v l i • torusFirstTreesPhysicalExternalVector ST D y rB rW out
            ((⟨v, l⟩, false))) g = 0
          rw [Finset.sum_apply]
          apply Finset.sum_eq_zero
          intro l _
          change K v l i * (if (out g).2 = true then _ else 0) = 0
          rw [hout.2, ite_eq_right hc, mul_zero]
        have himg : image = fun _ => 0 := by
          funext γ
          change (if o.2 = true then _ else 0) = 0
          rw [ite_eq_right hc]
        rw [himg, hval]
        exact ⟨by simp, hasSum_zero⟩

/-- The unit phase of the zero external image: for a white slot the characters
of the lifted white site and of the output, for a transformed black slot the
character of the output, the input lift and the column phase. -/
@[expose] noncomputable def torusFirstStepProjectedExternalPhase (y : Fin 3 → ℂ)
    {n t : ℕ} (S : SelectedPatchSupport n t) (zv : HexCoord) (i : Fin n) (white : Bool)
    (o : HexCoord) : ℂ :=
  let τ := torusFirstStepOrientationCharacter y
  let R := torusFirstStepModeCoordinates
  if white then (τ (R (S.white i + zv)))⁻¹ * τ (R o)
  else (τ (R o))⁻¹ * ((torusFirstStepModeGauge y)⁻¹ * τ (R zv) *
    torusFirstStepProjectedColumnPhase y S i)

theorem torusFirstStepProjectedExternalPhase_norm (y : Fin 3 → ℂ)
    {n t : ℕ} (S : SelectedPatchSupport n t) (zv : HexCoord) (i : Fin n) (white : Bool)
    (o : HexCoord) : ‖torusFirstStepProjectedExternalPhase y S zv i white o‖ = 1 := by
  have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  unfold torusFirstStepProjectedExternalPhase
  split <;>
    simp [hg, torusFirstStepOrientationCharacter_norm, torusFirstStepProjectedColumnPhase_norm]

/-- **The zero external image on the regular class.** Let the output `o` be the
physical occurrence of the window generator `k` (the convention of the bulk row,
`torusFirstStep_bulkWindowOutput_eq_outputOccurrence`). On canonical inputs of
size below `n / (18 C)`, with the canonical profile, the zero image of the
external entry `(x, o)` is the planar patch convolution vector of the lifted
patches at `k`, times the unit phase `torusFirstStepProjectedExternalPhase` and
the fixed planar output sign of `k`. -/
theorem torusFirstStep_projectedExternal_zeroImage {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (hprofile : D.profile = firstParametersProfile)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (z : Fin (r + 1) → rgPeriodLattice T.basis)
    (x : FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (o : HexVertex) (sites : ℕ ≃ HexCoord) (d : ℕ) (k : Fin (2 * d))
    (hk : firstTreeWindowOutput sites d k = torusFirstStepImageOutputOccurrence o) :
    let S'' v := ((firstTreeCanonicalInputData L M (p v)).2.2).translate (z v).val
    torusFirstStepProjectedExternalImage T L M D y (1 / Real.sqrt D.cutoff.d.1)
        (1 * Real.sqrt D.cutoff.d.1) p hi z x o 0 =
      torusFirstStepProjectedExternalPhase y ((firstTreeCanonicalInputData L M (p x.1.1)).2.2)
          (z x.1.1).val x.1.2 x.2 o.1 * torusFirstTreesPlanarOutputSign k *
        firstTreePatchConvolutionVector S'' D.cutoff D.profile.toFun D.cutoff.d.val 1
          (firstTreeWindowSite sites d) x k := by
  intro S''
  let τ := torusFirstStepOrientationCharacter y
  let R := torusFirstStepModeCoordinates
  let f := firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.1) 0
  have hτ (u : HexCoord) : τ u ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [torusFirstStepOrientationCharacter_norm]; exact one_ne_zero)
  have hg : torusFirstStepModeGauge y ≠ 0 := Complex.exp_ne_zero _
  have hz0 : ((0 : torusFirstStepModePeriodLattice T) : HexCoord) = 0 := rfl
  have hτ0 : τ⁻¹ (0 : HexCoord) = 1 := AddChar.map_zero_eq_one _
  -- the window generator of the output
  have hk' : (if k.val < d then ((0 : Fin 4), sites k.val) else (1, sites (k.val - d))) =
      ((if o.2 = false then 0 else 1 : Fin 4), selectedPatchFourierCoord (-o.1)) := by
    have h := hk
    unfold firstTreeWindowOutput torusFirstStepImageOutputOccurrence firstTreePlanarOccurrence at h
    simpa only [Bool.not_eq_true', dite_eq_ite] using h
  have hsfc (a b : HexCoord) : selectedPatchFourierCoord (-a) - selectedPatchFourierCoord (-b) =
      R (b - a) := selectedPatchFourierCoord_sub_eq_mode a b
  rcases x with ⟨⟨v, i⟩, c⟩
  cases c with
  | true =>
      by_cases hc : o.2 = false
      · have hlt : k.val < d := by
          by_contra h
          rw [ite_eq_right h, hc] at hk'
          simp at hk'
        have hsite : sites k.val = selectedPatchFourierCoord (-o.1) := by
          rw [ite_eq_left hlt, hc] at hk'
          exact (Prod.ext_iff.mp hk').2
        have hsign : torusFirstTreesPlanarOutputSign k = 1 := by
          unfold torusFirstTreesPlanarOutputSign; rw [ite_eq_left hlt]
        change (if o.2 = false then ((1 * Real.sqrt D.cutoff.d.1 : ℝ) : ℂ) *
            (((τ (R ((S'' v).white i)))⁻¹ * τ (R o.1)) *
              (τ⁻¹ (0 : torusFirstStepModePeriodLattice T).val *
                f (R ((S'' v).white i - o.1) + (0 : torusFirstStepModePeriodLattice T).val)))
            else 0) = _
        rw [ite_eq_left hc, hsign, hz0, hτ0, add_zero]
        unfold firstTreePatchConvolutionVector
        rw [ite_eq_left rfl, firstTreeTwoColourVector_apply_lt _ _ k hlt]
        change _ = (((τ (R ((S'' v).white i)))⁻¹ * τ (R o.1)) * 1) *
          (((1 * Real.sqrt D.cutoff.d.val : ℝ) : ℂ) *
            firstIntegrationExternalKernel D.cutoff.weights D.profile.toFun
              (2 * D.cutoff.d.val) 0
              (selectedPatchFourierCoord (-(S'' v).white i) - sites k.val))
        rw [hsite, hsfc, show R (o.1 - (S'' v).white i) = -R ((S'' v).white i - o.1) by
          rw [← map_neg, neg_sub]]
        have heven := torusFirstTrees_canonicalExternalKernel_even D.cutoff.weights
          (2 * D.cutoff.d.val) (R ((S'' v).white i - o.1))
        rw [← hprofile] at heven
        rw [heven]
        change _ = _ * (_ * f (R ((S'' v).white i - o.1)))
        ring
      · -- a white slot and a black output: both sides vanish
        have hge : d ≤ k.val := by
          by_contra h
          rw [ite_eq_left (not_le.mp h)] at hk'
          have := (Prod.ext_iff.mp hk').1
          cases ho : o.2
          · exact hc ho
          · rw [ho] at this; simp at this
        change (if o.2 = false then _ else 0) = _
        rw [ite_eq_right hc]
        unfold firstTreePatchConvolutionVector
        rw [ite_eq_left rfl, firstTreeTwoColourVector_apply_ge _ _ k hge, mul_zero]
  | false =>
      by_cases hc : o.2 = true
      · have hge : d ≤ k.val := by
          by_contra h
          rw [ite_eq_left (not_le.mp h), hc] at hk'
          simp at hk'
        have hsite : sites (k.val - d) = selectedPatchFourierCoord (-o.1) := by
          rw [ite_eq_right (not_lt.mpr hge)] at hk'
          exact (Prod.ext_iff.mp hk').2
        have hsign : torusFirstTreesPlanarOutputSign k = -1 := by
          unfold torusFirstTreesPlanarOutputSign; rw [ite_eq_right (not_lt.mpr hge)]
        let S := (firstTreeCanonicalInputData L M (p v)).2.2
        let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
        let K := rgTorusPatchMatrix (ST v)
          (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
        have hK := torusFirstStep_projectedCanonicalPatch_matrix_gauge_of_small F T hT L M (p v)
          (hi v) (hsmall v) D.cutoff.weights y hy0 hy1 hy2
        have hloc (u : HexCoord) : rgTorusLocalTwistGauge y u = τ u :=
          torusFirstTrees_localGauge_eq_orientationCharacter y hy0 hy1 hy2 u
        have hoff : ∀ u : HexCoord, u - honeycombOffset 2 = u := fun u => by
          rw [show honeycombOffset (2 : Fin 3) = (0 : HexCoord) by rfl, sub_zero]
        -- each column term at the zero image
        have hterm (l : Fin (firstTreeCanonicalInputData L M (p v)).1) :
            K l i * (((τ (R o.1))⁻¹ * τ (R ((S'' v).black l))) *
              (τ⁻¹ (0 : torusFirstStepModePeriodLattice T).val *
                f (R (o.1 - (S'' v).black l) + (0 : torusFirstStepModePeriodLattice T).val))) =
            ((τ (R o.1))⁻¹ * ((torusFirstStepModeGauge y)⁻¹ * τ (R (z v).val) *
              torusFirstStepProjectedColumnPhase y S i)) *
              (selectedPatchMatrix S D.cutoff.weights l i * f (R (o.1 - (S'' v).black l))) := by
          rw [hz0, hτ0, add_zero]
          have hKe : K l i = (if S.patch l = none then 1 else
              (torusFirstStepModeGauge y)⁻¹ *
                (rgTorusLocalTwistGauge y (R (S.black l)))⁻¹) *
              selectedPatchMatrix S D.cutoff.weights l i *
              (if S.patch i = none then 1 else
                rgTorusLocalTwistGauge y (R (S.white i -
                  honeycombOffset 2))) := by
            have h := congrFun (congrFun hK l) i
            simpa only [Matrix.diagonal_mul, Matrix.mul_diagonal] using h
          have hbl : R ((S'' v).black l) = R (S.black l) + R (z v).val := map_add R _ _
          rw [hKe, hbl, AddChar.map_add_eq_mul]
          simp only [hloc, hoff]
          unfold torusFirstStepProjectedColumnPhase
          by_cases hl : S.patch l = none
          · by_cases hli : l = i
            · subst hli
              simp only [hl, ite_true, selectedPatchMatrix]
              have h1 := hτ (R (S.black l))
              have h2 := hτ (R o.1)
              field_simp
              ring
            · simp [hl, hli, selectedPatchMatrix]
          · by_cases hsame : S.patch i = S.patch l
            · simp only [hl, ite_false, selectedPatchMatrix, hsame, ite_true]
              have h1 := hτ (R (S.black l))
              have h2 := hτ (R o.1)
              field_simp
              ring
            · simp [hl, hsame, selectedPatchMatrix]
        change (if o.2 = true then -((1 / Real.sqrt D.cutoff.d.1 : ℝ) : ℂ) *
            ∑ l, K l i * (((τ (R o.1))⁻¹ * τ (R ((S'' v).black l))) *
              (τ⁻¹ (0 : torusFirstStepModePeriodLattice T).val *
                f (R (o.1 - (S'' v).black l) + (0 : torusFirstStepModePeriodLattice T).val)))
            else 0) = _
        rw [ite_eq_left hc, Finset.sum_congr rfl (fun l _ => hterm l), ← Finset.mul_sum, hsign]
        unfold firstTreePatchConvolutionVector
        rw [ite_eq_right Bool.false_ne_true, firstTreeTwoColourVector_apply_ge _ _ k hge]
        change _ = ((τ (R o.1))⁻¹ * ((torusFirstStepModeGauge y)⁻¹ * τ (R (z v).val) *
            torusFirstStepProjectedColumnPhase y S i)) * (-1) *
          (((1 / Real.sqrt D.cutoff.d.val : ℝ) : ℂ) *
            firstBalanceBlackKernel (S'' v) D.cutoff.weights D.profile.toFun (2 * D.cutoff.d.val) i
              ((firstTreePatchBlackPosition (S'' v) i).1 - sites (k.val - d)))
        have hcentre : (firstTreePatchBlackPosition (S'' v) i).1 = firstBalanceBlackCentre (S'' v) i := by
          unfold firstTreePatchBlackPosition firstBalanceBlackCentre firstTreePatchWhitePosition
          split <;> rfl
        rw [hcentre, hsite]
        unfold firstBalanceBlackKernel
        rw [selectedPatchMatrix_translate]
        have hinner (l : Fin (firstTreeCanonicalInputData L M (p v)).1) :
            selectedPatchFourierCoord (-(S'' v).black l) -
              (firstBalanceBlackCentre (S'' v) i -
                (firstBalanceBlackCentre (S'' v) i - selectedPatchFourierCoord (-o.1))) =
            R (o.1 - (S'' v).black l) := by
          rw [sub_sub_cancel, hsfc]
        simp only [hinner]
        change _ = _ * _ * (_ * ∑ l, selectedPatchMatrix S D.cutoff.weights l i *
          f (R (o.1 - (S'' v).black l)))
        ring
      · -- a black slot and a white output: both sides vanish
        have hlt : k.val < d := by
          by_contra h
          rw [ite_eq_right h] at hk'
          have := (Prod.ext_iff.mp hk').1
          cases ho : o.2
          · rw [ho] at this; simp at this
          · exact hc ho
        change (if o.2 = true then _ else 0) = _
        rw [ite_eq_right hc]
        unfold firstTreePatchConvolutionVector
        rw [ite_eq_right Bool.false_ne_true, firstTreeTwoColourVector_apply_lt _ _ k hlt, mul_zero]

end TiltedIsing.Impl.RG
