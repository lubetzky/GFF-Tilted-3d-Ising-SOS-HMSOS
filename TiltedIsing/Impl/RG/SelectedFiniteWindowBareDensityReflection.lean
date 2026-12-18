-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeLineSymmetry
public import TiltedIsing.Impl.RG.SelectedFiniteWindowBareChiralitySwap
import all TiltedIsing.Impl.RG.SelectedFiniteWindowBareChiralitySwap
import all TiltedIsing.Impl.RG.ReferenceUVTorusBarePotentialChart
import all TiltedIsing.Impl.RG.ReferenceUVGaussianPotential
import TiltedIsing.Impl.RG.ReferencePlanarAdaptedSelectedMeasure
import all TiltedIsing.Impl.RG.FiniteWindowPinnedMajorant
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure

/-! # Reflection of the pinned bare UV density -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private def reflectSecond : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)

private theorem reflectSecond_apply (x : ℝ × ℝ) : reflectSecond x = (x.1,-x.2) := rfl

private theorem bareHaarOnLift_measurePreserving_secondReflection {n : ℕ} (L : ℝ)
    (a : Fin n) :
    MeasurePreserving (fun (x : Fin n → ℝ × ℝ) i => reflectSecond (x i))
      (referenceUV_bareHaarOnLift L a) (referenceUV_bareHaarOnLift L a) := by
  let B := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  let m (i : Fin n) : Measure (ℝ × ℝ) :=
    if i = a then Measure.dirac 0 else volume.restrict B
  have (i : Fin n) : IsFiniteMeasure (m i) := by
    dsimp [m]
    split_ifs
    · infer_instance
    · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have hVol : MeasurePreserving reflectSecond volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hB : reflectSecond ⁻¹' B = B := by
    ext x
    simp [B, reflectSecond_apply, dist_zero_right, Prod.norm_def]
  have hRestrict : MeasurePreserving reflectSecond (volume.restrict B) (volume.restrict B) := by
    have h := hVol.restrict_preimage (measurableSet_closedBall : MeasurableSet B)
    rwa [hB] at h
  have hFactor (i : Fin n) : MeasurePreserving reflectSecond (m i) (m i) := by
    dsimp only [m]
    split_ifs
    · exact ⟨reflectSecond.measurable, by
        rw [Measure.map_dirac' reflectSecond.measurable]
        simp [reflectSecond_apply, Prod.zero_eq_mk]⟩
    · exact hRestrict
  exact measurePreserving_pi m m hFactor

/-- Reflecting the second coordinate at every bare site preserves the
signed Gaussian potential measure with its original pin. -/
theorem finiteWindow_barePinnedMeasure_map_secondReflection {r q : ℕ} (w : Window)
    (a : Fin (2*r+q)) :
    (referenceUV_barePinnedMeasure w.L (referenceUV_gaussianTorusPotential w.L) a).map
      (fun x i => ((x i).1,-(x i).2)) =
    (referenceUV_barePinnedMeasure w.L (referenceUV_gaussianTorusPotential w.L) a :
      VectorMeasure (ReferenceUVBarePositions r q) ℂ) := by
  let m := referenceUV_bareHaarOnLift w.L a
  let e : ReferenceUVBarePositions r q → ReferenceUVBarePositions r q :=
    fun x i => reflectSecond (x i)
  let v := referenceUV_gaussianTorusPotential w.L
  let P := referenceUV_barePotentialDensity (r := r) (q := q) w.L v
  have hm : MeasurePreserving e m m := bareHaarOnLift_measurePreserving_secondReflection w.L a
  have hP : Integrable P m :=
    barePotentialDensity_integrable w.L v ((packet9_gaussianPotential_continuous_and_bound w.L w.pos).1) a
  have hEq : P ∘ e = P := by
    funext x
    simp only [Function.comp_apply, P, referenceUV_barePotentialDensity]
    apply Finset.prod_congr rfl
    intro k _
    let y := x (referenceUV_barePair k 0)
    let z := x (referenceUV_barePair k 1)
    change v (referenceUV_toSquareTorus w.L (reflectSecond y - reflectSecond z)) =
      v (referenceUV_toSquareTorus w.L (y-z))
    rw [show reflectSecond y - reflectSecond z = reflectSecond (y-z) by
      exact Prod.ext rfl (by simp [reflectSecond_apply]; ring)]
    simp only [v, referenceUV_gaussianTorusPotential_toSquareTorus, reflectSecond_apply, theta_neg]
  change (m.withDensityᵥ P).map e = m.withDensityᵥ P
  have hPush := referencePlanar_weightedPushforward_of_integrable m e hm.measurable id measurable_id P
    (hm.map_eq.symm ▸ hP)
  simpa only [hEq, Function.id_comp, hm.map_eq, VectorMeasure.map_id] using hPush

/-- Exchange the two sites of each polarized ordinary quartic vertex. -/
@[expose] def finiteWindow_bareChiralitySwapSites (r : ℕ) : Equiv.Perm (Fin (2*r+0)) :=
  let e : Fin r × Fin 2 ≃ Fin (2*r+0) :=
    (finProdFinEquiv (m := r) (n := 2)).trans (finCongr (by omega))
  e.symm.trans ((Equiv.prodCongr (Equiv.refl (Fin r)) (Equiv.swap 0 1)).trans e)

private theorem bareChiralitySwapSites_pair {r : ℕ} (i : Fin r) (j : Fin 2) :
    finiteWindow_bareChiralitySwapSites r (referenceUV_barePair (q := 0) i j) =
      referenceUV_barePair i (Equiv.swap 0 1 j) := by
  let e : Fin r × Fin 2 ≃ Fin (2*r+0) := finProdFinEquiv.trans (finCongr (by omega))
  have hPair (k : Fin 2) : referenceUV_barePair (q := 0) i k = e (i,k) := by
    apply Fin.ext
    change 2*i.val+k.val = k.val+2*i.val
    exact Nat.add_comm _ _
  rw [hPair j, hPair (Equiv.swap 0 1 j)]
  change e ((Equiv.prodCongr (Equiv.refl (Fin r)) (Equiv.swap 0 1)) (e.symm (e (i,j)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The two-site exchange agrees with the site of every exchanged
Grassmann slot, including the slot chosen as the pin. -/
theorem finiteWindow_bareSite_chiralitySwapSlots {r : ℕ}
    (z : JetKernelOneStepInputSlots (referenceUV_bareDegree r 0)) :
    referenceUV_bareSite (finiteWindow_bareChiralitySwapSlots r z) =
      finiteWindow_bareChiralitySwapSites r (referenceUV_bareSite z) := by
  rcases z with ⟨i,j⟩
  have hi : i.val < r := by have := i.isLt; omega
  have hj : j.val < 4 := by
    simpa only [referenceUV_bareDegree, if_pos hi] using j.isLt
  let k : Fin r := ⟨i.val,hi⟩
  let b : Fin 2 := ⟨j.val/2, by omega⟩
  have hSite : referenceUV_bareSite (⟨i,j⟩ :
      JetKernelOneStepInputSlots (referenceUV_bareDegree r 0)) = referenceUV_barePair k b := by
    apply Fin.ext
    simp only [referenceUV_bareSite, dif_pos hi, referenceUV_barePair, k, b]
  rw [hSite, bareChiralitySwapSites_pair]
  let z' := finiteWindow_bareChiralitySwapSlots r ⟨i,j⟩
  have hi' : z'.1.val < r := hi
  have hSwap (a : Fin 2) : (Equiv.swap 0 1 a).val = if a.val = 0 then 1 else 0 := by
    fin_cases a <;> decide
  have hVal : z'.2.val = if j.val < 2 then j.val+2 else j.val-2 :=
    bareChiralitySwapSlots_snd_val ⟨i,j⟩
  apply Fin.ext
  change (referenceUV_bareSite z').val = _
  simp only [referenceUV_bareSite, dif_pos hi', referenceUV_barePair, hSwap, hVal, b]
  change 2*i.val + (if j.val < 2 then j.val+2 else j.val-2)/2 =
    2*i.val + (if j.val/2 = 0 then 1 else 0)
  split_ifs <;> omega

/-- Exchanging the two Gaussian density sites at each ordinary vertex
transports the pin to the exchanged site and preserves the signed weight. -/
theorem finiteWindow_barePinnedMeasure_map_chiralitySwapSites {r : ℕ} (w : Window)
    (a : Fin (2*r+0)) :
    let E := finiteWindow_bareChiralitySwapSites r
    (referenceUV_barePinnedMeasure w.L (referenceUV_gaussianTorusPotential w.L) a).map
      (fun x i => x (E.symm i)) =
    (referenceUV_barePinnedMeasure w.L (referenceUV_gaussianTorusPotential w.L) (E a) :
      VectorMeasure (ReferenceUVBarePositions r 0) ℂ) := by
  intro E
  let X := ReferenceUVBarePositions r 0
  let B := Metric.closedBall (0 : ℝ × ℝ) (w.L/2)
  let M (b i : Fin (2*r+0)) : Measure (ℝ × ℝ) :=
    if i = b then Measure.dirac 0 else volume.restrict B
  let m (b : Fin (2*r+0)) := referenceUV_bareHaarOnLift w.L b
  let v := referenceUV_gaussianTorusPotential w.L
  let P := referenceUV_barePotentialDensity (r := r) (q := 0) w.L v
  let e : X ≃ᵐ X := MeasurableEquiv.piCongrLeft (fun _ => ℝ × ℝ) E
  have he (x : X) (i : Fin (2*r+0)) : e x i = x (E.symm i) := by
    obtain ⟨j,rfl⟩ := E.surjective i
    rw [Equiv.symm_apply_apply]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ × ℝ) E x j
  have (i : Fin (2*r+0)) : IsFiniteMeasure (M (E a) i) := by
    dsimp only [M]
    split_ifs
    · infer_instance
    · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have hm : MeasurePreserving e (m a) (m (E a)) := by
    have h := measurePreserving_piCongrLeft (M (E a)) E
    have hSrc : (fun i => M (E a) (E i)) = M a := by
      funext i
      simp [M, E.injective.eq_iff]
    rw [hSrc] at h
    exact h
  have hP : Integrable P (m (E a)) :=
    barePotentialDensity_integrable w.L v ((packet9_gaussianPotential_continuous_and_bound w.L w.pos).1) _
  have hEq : P ∘ e = P := by
    funext x
    simp only [Function.comp_apply, P, referenceUV_barePotentialDensity]
    apply Finset.prod_congr rfl
    intro k _
    have hPair (i : Fin 2) :
        E.symm (referenceUV_barePair (q := 0) k i) = referenceUV_barePair k (Equiv.swap 0 1 i) := by
      apply E.injective
      rw [Equiv.apply_symm_apply, bareChiralitySwapSites_pair, Equiv.swap_apply_self]
    rw [he, he, hPair 0, hPair 1, Equiv.swap_apply_left, Equiv.swap_apply_right, ← neg_sub]
    simp only [v, referenceUV_gaussianTorusPotential_toSquareTorus, Prod.fst_neg, Prod.snd_neg, theta_neg]
  rw [show (fun (x : X) i => x (E.symm i)) = e from funext fun x => funext (he x) |>.symm]
  change ((m a).withDensityᵥ P).map e = (m (E a)).withDensityᵥ P
  have hPush := referencePlanar_weightedPushforward_of_integrable (m a) e hm.measurable id measurable_id P
    (hm.map_eq.symm ▸ hP)
  simpa only [hEq, Function.id_comp, hm.map_eq, VectorMeasure.map_id] using hPush

/-- At the same retained selection, reflecting the bare positions exchanges
the chirality argument of the native line in the signed logarithm. -/
theorem finiteWindow_bandLogDensity_secondReflection (w : Window) {r q f : ℕ}
    (η : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Slots f q) (x : ReferenceUVBarePositions r q) :
    let a := referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L) η s j
    a.bandLogDensity (fun ω y => -nativeLine w ω y) (fun i => ((x i).1,-(x i).2)) =
      a.bandLogDensity (fun ω y => -nativeLine w (!ω) y) x := by
  intro a
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun y => (y.1,-y.2)
      map_add' := fun y z => Prod.ext rfl (neg_add _ _)
      map_smul' := fun b y => Prod.ext rfl (by simp) }
  change a.bandLogDensity (fun ω y => -nativeLine w ω y) (fun i => T (x i)) = _
  simp only [a, referencePlanar_bareSelection_bandLogDensity]
  rw [referencePlanar_bareSelection_bandLogDensity_linear]
  congr 1
  funext ω y
  change -nativeLine w ω (y.1,-y.2) = -nativeLine w (!ω) y
  rw [← Bool.not_not ω, nativeLine_secondReflection]
  simp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
