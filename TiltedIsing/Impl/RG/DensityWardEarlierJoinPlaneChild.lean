-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardEarlierJoinConnectedLimit
public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrackLabels
import all TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrackLabels

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The signed plane child of a two-source root keeps its two marked slots
in the carry, proper unary and positive ordinary branches. -/
@[expose] noncomputable def earlierJoinPlaneChild {I : Type}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (ordinary : I → NativeEarlierJoinWord 0) (a : NativeEarlierJoinWord 2) :
    earlierJoinChildren ordinary a → NativeEarlierJoinWord 2
  | .inl (.inl _) => {a with measure := (nativeDivisor D g j)⁻¹^(a.degree/2) • a.measure}
  | .inl (.inr K) =>
    ⟨K.val.degree, K.val.colors, K.val.directions (fun _ => a.dirs), K.val.degree_even,
      K.val.degree_pos, fun _ => a.dirs_length _, K.val.coefficient
        (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) 0 (fun _ => a.dirs)
        (fun l => ⟨0,l⟩) (fun _ => (nativeDivisor D g j)⁻¹^(a.degree/2) • a.measure) (fun _ => 1) 1⟩
  | .inr ⟨n, p, K⟩ =>
    let words := earlierJoinWords a ordinary p
    let divided := earlierJoinWords
      {a with measure := (nativeDivisor D g j)⁻¹^(a.degree/2) • a.measure} ordinary p
    ⟨K.degree, K.colors, K.directions (fun k => (words k).dirs), K.degree_even, K.degree_pos,
      fun l => let k := K.pick (.inr (.inr l)); (words k.1).dirs_length k.2, K.coefficient
        (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g j)) 0 (fun k => (words k).dirs)
        (twoSourceTransferRootSlots (n+1)) (fun k => (divided k).measure) (fun _ => 1) 1⟩

private theorem earlierJoinChild_labels_eq_plane
    {I : Type} (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)] (j : ℕ)
    (o : I → NativeEarlierJoinWord 0) (a : NativeEarlierJoinWord 2) (p : earlierJoinChildren o a) :
    earlierJoinWordLabels (earlierJoinChild D g L j o a p) =
      earlierJoinWordLabels (earlierJoinPlaneChild D g j o a p) := by
  rcases p with ((u | K) | ⟨n, pick, K⟩) <;>
    simp only [earlierJoinWordLabels, earlierJoinChild, earlierJoinPlaneChild, earlierJoinConnectedWord]

/-- Changing the volume and the input coefficient measures preserves
the degree of each selected child. -/
theorem earlierJoinChild_degree_eq_plane
    {I : Type} (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)] (j : ℕ)
    (o : I → NativeEarlierJoinWord 0) (a : NativeEarlierJoinWord 2) (p : earlierJoinChildren o a)
    (A : VM a.degree 2) (O : ∀ k, VM (o k).degree 0) :
    (earlierJoinChild D g L j (fun k => {o k with measure := O k}) {a with measure := A} p).degree =
      (earlierJoinPlaneChild D g j o a p).degree := by
  rcases p with ((u | K) | ⟨n, pick, K⟩) <;>
    simp only [earlierJoinChild, earlierJoinPlaneChild, earlierJoinConnectedWord]; rfl

/-- Iterate the signed plane children from the marked birth words. -/
@[expose] noncomputable def nativeEarlierJoinPlaneTrack {H : Type} (birth : H → NativeEarlierJoinWord 2)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (start : ℕ)
    {I : ℕ → Type} (ordinary : ∀ j, I j → NativeEarlierJoinWord 0) :
    ℕ → Σ J : Type, J → NativeEarlierJoinWord 2
  | 0 => ⟨H, birth⟩
  | n+1 =>
    let prev := nativeEarlierJoinPlaneTrack birth D g start ordinary n
    ⟨Σ i : prev.1, earlierJoinChildren (ordinary (start+n)) (prev.2 i),
      fun p => earlierJoinPlaneChild D g (start+n) (ordinary (start+n)) (prev.2 p.1) p.2⟩

/-- The moving torus and signed plane tracks share every occurrence
label at finite depth, including both marked slots through joins. -/
theorem nativeEarlierJoinTrack_equiv_planeTrack
    {H : Type} (birth planeBirth : H → NativeEarlierJoinWord 2)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) [Fact (0 < packet7InitialRadius D / 2 * L)]
    (start lag : ℕ) {I : ℕ → Type} (ordinary planeOrdinary : ∀ j, I j → NativeEarlierJoinWord 0)
    (hBirth : ∀ a, earlierJoinWordLabels (birth a) = earlierJoinWordLabels (planeBirth a))
    (hOrd : ∀ j a, earlierJoinWordLabels (ordinary j a) = earlierJoinWordLabels (planeOrdinary j a)) :
    let U := nativeEarlierJoinTrack birth D g L start ordinary lag
    let V := nativeEarlierJoinPlaneTrack planeBirth D g start planeOrdinary lag
    ∃ e : U.1 ≃ V.1, ∀ a, earlierJoinWordLabels (U.2 a) = earlierJoinWordLabels (V.2 (e a)) := by
  induction lag with
  | zero => exact ⟨Equiv.refl H, hBirth⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    have ho : eraseMeasure ∘ ordinary (start+n) = eraseMeasure ∘ planeOrdinary (start+n) :=
      funext fun a => erase_of_labels (hOrd (start+n) a)
    let U := nativeEarlierJoinTrack birth D g L start ordinary n
    let V := nativeEarlierJoinPlaneTrack planeBirth D g start planeOrdinary n
    let h (a : U.1) : earlierJoinChildren (ordinary (start+n)) (U.2 a) =
        earlierJoinChildren (planeOrdinary (start+n)) (V.2 (e a)) :=
      childLabels_congr (erase_of_labels (he a)) ho
    simp only [nativeEarlierJoinTrack, nativeEarlierJoinPlaneTrack]
    refine ⟨Equiv.sigmaCongr e (fun a => Equiv.cast (h a)), ?_⟩
    rintro ⟨a, p⟩
    have hChild := eraseChild_congr D g L D g L (start+n) (erase_of_labels (he a)) ho p
    exact (congrArg (fun word : NativeEarlierJoinWord 2 => earlierJoinWordLabels word) hChild).trans
      (earlierJoinChild_labels_eq_plane D g L (start+n) (planeOrdinary (start+n)) (V.2 (e a)) (cast (h a) p))

/-- Each branch of the moving joined history has the explicit signed
plane child on the same occurrence labels. Bounds for the finitely many
inputs of a branch are assembled from their individual spatial prices. -/
theorem earlierJoinChild_weightedVariation_tendsto_planeChild
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
      (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      ‖nativeStepRatio D g j‖ < 1/4 →
      ∀ {I : Type} (ordinary : I → NativeEarlierJoinWord 0) (a : NativeEarlierJoinWord 2),
      let Side := {L : ℝ // 0 < L}
      let l : Filter Side := comap Subtype.val atTop
      let T (L : Side) := packet7InitialRadius D / 2 * L.val
      let R := ((2 : ℝ)^j)⁻¹
      let mass (L : Side) {f m : ℕ} (μ : VM f m) :=
        let : Fact (0 < R*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
          (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (R • x) ∂μ.variation
      let planeMass {f m : ℕ} (μ : VM f m) :=
        ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂μ.variation
      let scale := (nativeDivisor D g j)⁻¹^(a.degree/2)
      ∀ (A : Side → VM a.degree 2) (O : Side → ∀ k : I, VM (ordinary k).degree 0)
        (B : ℝ≥0∞) (C : I → ℝ≥0∞), B < ⊤ → (∀ k, C k < ⊤) →
      planeMass (scale • a.measure) < ⊤ →
      (∀ k, planeMass (ordinary k).measure < ⊤) →
      (∀ᶠ L in l, mass L (scale • A L) ≤ B ∧ mass L (scale • a.measure) ≤ B) →
      (∀ k, ∀ᶠ L in l, mass L (O L k) ≤ C k ∧ mass L (ordinary k).measure ≤ C k) →
      Tendsto (fun L => mass L (scale • A L - scale • a.measure)) l (𝓝 0) →
      (∀ k, Tendsto (fun L => mass L (O L k - (ordinary k).measure)) l (𝓝 0)) →
      ∀ p : earlierJoinChildren ordinary a, Tendsto (fun L =>
        let : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        let o k := {ordinary k with measure := O L k}
        let u := {a with measure := A L}
        let child := earlierJoinChild D g L.val j o u p
        let h := earlierJoinChild_degree_eq_plane D g L.val j ordinary a p (A L) (O L)
        mass L (cast (congrArg (fun f => VM f 2) h) child.measure -
          (earlierJoinPlaneChild D g j ordinary a p).measure)) l (𝓝 0) := by
  obtain ⟨κu, hκu, hUnary⟩ := earlierJoinChild_unary_weightedVariation_tendsto P
  obtain ⟨κc, hκc, hConnected⟩ := earlierJoinConnectedChild_tendsto_of_movingWords P
  refine ⟨min κu κc, lt_min hκu hκc, ?_⟩
  intro i g j κ hκ hCap D hRatio I ordinary a Side l T R mass planeMass scale A O B C hB hC
    hPlane hOrd hRoot hOrdBounds hRootLimit hOrdLimit p
  rcases p with ((u | K) | ⟨n, pick, K⟩)
  · refine hRootLimit.congr fun L => ?_
    simp only [earlierJoinChild, earlierJoinPlaneChild]; rfl
  · let : Nonempty (Fin a.degree ⊕ Fin 2) := ⟨.inl ⟨0,a.positive⟩⟩
    let : IsFiniteMeasure (scale • a.measure).variation := ⟨by
      rw [← lintegral_one]
      exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ (R • x)).trans_lt hPlane⟩
    -- The proper unary contraction does not use the ordinary input words.
    have h := hUnary i g j κ hκ (hCap.trans (min_le_left ..)) hRatio ordinary a K A B
      hB.ne hPlane hRoot hRootLimit
    refine h.congr fun L => ?_
    simp only [earlierJoinChild, earlierJoinPlaneChild]; rfl
  · let cap := B + ∑ k, C (pick k)
    have hCapFin : cap < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨hB, ENNReal.sum_lt_top.mpr fun k _ => hC (pick k)⟩
    have hRootCap : B ≤ cap := le_self_add
    have hOrdCap (k : Fin (n+1)) : C (pick k) ≤ cap := by
      apply le_trans (Finset.single_le_sum (f := fun k => C (pick k)) (fun _ _ => bot_le) (Finset.mem_univ k))
      exact le_add_self
    have hFamily := (eventually_all_finset (Finset.univ : Finset (Fin (n+1)))).mpr
      (fun k _ => hOrdBounds (pick k))
    have h := hConnected i g j κ hκ (hCap.trans (min_le_right ..)) hRatio a ordinary pick K A O cap
      hCapFin.ne hPlane (fun k => hOrd (pick k)) (by
        filter_upwards [hRoot, hFamily] with L hL hAt
        exact ⟨hL.1.trans hRootCap, hL.2.trans hRootCap, fun k =>
          ⟨(hAt k (Finset.mem_univ k)).1.trans (hOrdCap k), (hAt k (Finset.mem_univ k)).2.trans (hOrdCap k)⟩⟩)
      hRootLimit (fun k => hOrdLimit (pick k))
    refine h.congr fun L => ?_
    simp only [earlierJoinChild, earlierJoinPlaneChild, earlierJoinConnectedWord]; rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
