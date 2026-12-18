-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryLiftTuplePeriod
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryPreparedCutoff
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftLimit
import all TiltedIsing.Impl.Reference.C3WardVacuumIncomingReadout
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftPlanarFinite
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation

/-! # Cutoff-first auxiliary kinetic limit on fixed bare word tuples -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem bareWord_coord_tendsto_of_etvDist {f : ℕ}
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (β : Fin f → Bool × Bool)
    (u : Finset (Fin (4*irDim c L))) (U : ℕ → VM f 0) (V : VM f 0)
    [IsFiniteMeasure V.variation] (hU : ∀ N, IsFiniteMeasure (U N).variation)
    (hCut : Tendsto (fun N => VectorMeasure.etvDist (U N) V) atTop (𝓝 0)) :
    Tendsto (fun N => (basis _).coord u (nativeSuccessorPairedJetWord c L T a β (fun _ => []) (U N)))
      atTop (𝓝 ((basis _).coord u (nativeSuccessorPairedJetWord c L T a β (fun _ => []) V))) := by
  let F := nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) β (fun _ => [])
  obtain ⟨hFm, H, hH⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded
    c L T a ((basis _).coord u) β (fun _ => [])
  have hp : Measurable (fun x : Pos f 0 => x ∘ (Sum.inl : Fin f → Slots f 0)) :=
    Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i)
  have h := wardRestoredPair_tendsto_of_etvDist T (fun x : Pos f 0 => F (x ∘ Sum.inl))
    (hFm.comp hp) H (fun x => hH (x ∘ Sum.inl)) V U hU
    (hCut.congr fun N => VectorMeasure.etvDist_comm _ _)
  simpa only [coord_nativeSuccessorPairedJetWord, nativeSuccessorPairedJetCoord,
    nativeOrdinaryLabelledRetainedRead, F, List.map_nil, Function.comp_apply] using h

private theorem kineticCumulant_tendsto_of_coords {n : ℕ}
    (Q : GMT20Parameters) (c B : ℝ) (Z : ℕ → ℂ) (z : ℂ)
    (hz : ‖z‖ < 1/2) (hZ : Tendsto Z atTop (𝓝 z))
    (Y : ℕ → Fin n → Alg (irDim c B)) (V : Fin n → Alg (irDim c B))
    (hY : ∀ k u, Tendsto (fun N => (basis _).coord u (Y N k))
      atTop (𝓝 ((basis _).coord u (V k)))) :
    Tendsto (fun N => centeredCumulantTest (Matrix.diagonal (Q.shellCovariance c B 0 (Z N)))
      (nativeKineticTestTwo c B) (Y N)) atTop
      (𝓝 (centeredCumulantTest (Matrix.diagonal (Q.shellCovariance c B 0 z))
        (nativeKineticTestTwo c B) V)) := by
  classical
  let b := basis (irDim c B)
  let F (t : ℂ) := centeredCumulantTest (n := n) (Matrix.diagonal (Q.shellCovariance c B 0 t))
    (nativeKineticTestTwo c B)
  let read (p : Fin n → Finset (Fin (4*irDim c B))) (t : ℂ) := F t (fun k => b (p k))
  have hRead p : Tendsto (fun N => read p (Z N)) atTop (𝓝 (read p z)) :=
    centeredKineticTest_cutoff_tendsto Q c B _ _ Z z hz hZ
  have hExpand (t : ℂ) (W : Fin n → Alg (irDim c B)) :
      F t W = ∑ p, (∏ k, b.coord (p k) (W k)) * read p t := by
    have h : W = fun k => ∑ u, b.repr (W k) u • b u := funext fun k => (b.sum_repr (W k)).symm
    conv_lhs => rw [h]
    rw [(F t).map_sum]
    simp only [MultilinearMap.map_smul_univ, smul_eq_mul, Module.Basis.coord_apply]
    rfl
  have h := tendsto_finsetSum Finset.univ (fun p _ =>
    (tendsto_finsetProd Finset.univ fun k _ => hY k (p k)).mul (hRead p))
  exact (h.congr fun N => (hExpand (Z N) (Y N)).symm).trans_eq (congrArg 𝓝 (hExpand z V).symm)

/-- Raw kinetic logarithmic-order summand on the compensated
covariance, for derivative-free ordinary position words. -/
@[expose] noncomputable def selectedAuxiliaryBareWordKineticRead
    (D : AdaptedInfraredCutoffData) (B : {B : ℝ // 0 < B}) (z : ℂ)
    {r : ℕ} {f : Fin (r+1) → ℕ} (β : ∀ k, Fin (f k) → Bool × Bool)
    (U : ∀ k, VM (f k) 0) : ℂ :=
  let c := packet7InitialRadius D
  let Q := packet7C3Parameters D
  let T := c/2 * B.val
  let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) B.property⟩
  let X k := nativeSuccessorPairedJetWord c B.val T a (β k) (fun _ => []) (U k)
  ((r+1).factorial : ℂ)⁻¹ * nativeKineticTestTwo c B.val (phiEmbed
    (gaussianCovarianceJointCumulant (Matrix.diagonal (Q.shellCovariance c B.val 0 z))
      (fun k => splitAlg (substitute (X k)))))

/-- A fixed tuple of positive bare words has a signed cutoff-first
kinetic limit as the auxiliary period increases. The limiting incoming
ratio is shared by all the slots. -/
theorem selectedAuxiliaryBareWordTuple_cutoff_then_period_of_ratio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b)
    {L : ℝ} (hL : 1 ≤ L) (hSize : 1 ≤ (packet7InitialRadius (packet7C3SelectedChart P i)/2)*L)
    (g : ℝ) (z : ℂ) (hz : ‖z‖ < 1/4)
    {r : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ k, Even (f k)) (hf₂ : ∀ k, 2 ≤ f k)
    (p : Fin (r+1) → ℕ) (hp : ∀ k, 0 < p k)
    (β : ∀ k, Fin (f k) → Bool × Bool) (o : ∀ k, Slots (f k) 0) :
    let D := packet7C3SelectedChart P i
    let w (N : ℕ) : Window := ⟨D,L,zero_lt_one.trans_le hL,N⟩
    let Z (N : ℕ) := zAt (w N) g 0
    let X (N : ℕ) (k : Fin (r+1)) :=
      ((lift (w N) (p k) Fin.elim0 (β k) (o k)).plane).map (fun x => (packet7InitialRadius D/2) • x)
    Tendsto Z atTop (𝓝 z) →
    ∃ v : {B : ℝ // 0 < B} → ℂ, ∃ V : ℂ,
      (∀ B, Tendsto (fun N => selectedAuxiliaryBareWordKineticRead D B (Z N) β (X N))
        atTop (𝓝 (v B))) ∧ Tendsto v (comap Subtype.val atTop) (𝓝 V) := by
  classical
  intro D w Z X hZ
  let c := packet7InitialRadius D
  let Q := packet7C3Parameters D
  let a : ℂ := (Real.sqrt ((c/2)^3 * Q.sqrtDisc) : ℂ)⁻¹
  have he (k : Fin (r+1)) : 0 < f k := zero_lt_two.trans_le (hf₂ k)
  choose V hMass hCut using fun k =>
    finiteWindow_ordinaryLift_cutoff_tendsto_with_planarMass D hL hSize (p k) (f k)
      (hp k) (hf₂ k) (hf k) (β k) (o k)
  let U (k : Fin (r+1)) := (V k).map (fun x => (c/2) • x)
  have hVary (κ : ℝ) (k : Fin (r+1)) :
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂(U k).variation) < ⊤ := by
    let : Nonempty (Slots (f k) 0) := ⟨o k⟩
    refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_lt ?_
    rw [lintegral_map (referencePlanar_steinerWeight_measurable κ) (measurable_const_smul _)]
    exact hMass k κ (c/2)
  have hW (k : Fin (r+1)) (M : VM (f k) 0) :
      (∫⁻ x, referencePlanar_steinerWeight 0 ((0 : ℝ) • x) ∂M.variation) = M.variation univ := by
    let : Nonempty (Slots (f k) 0) := ⟨o k⟩
    have h (x : Pos (f k) 0) : referencePlanar_steinerWeight 0 ((0 : ℝ) • x) = 1 := by
      simp [referencePlanar_steinerWeight, referenceUV_steinerTupleWeight, referenceUV_steinerWeight]
    simp only [h, lintegral_one]
  letI : ∀ k, IsFiniteMeasure (V k).variation := fun k => ⟨(hW k (V k)) ▸ hMass k 0 0⟩
  letI : ∀ k, IsFiniteMeasure (U k).variation := fun k =>
    isFiniteMeasure_of_le _ (VectorMeasure.variation_map_le (μ := V k))
  have hFin (N k) : IsFiniteMeasure (X N k).variation := by
    let A := (lift (w N) (p k) Fin.elim0 (β k) (o k)).plane
    have h := finiteWindowLift_planarSteinerMass_lt_top (w N) (p k) hL (hf k) 0 0
      Fin.elim0 (β k) (o k)
    let : IsFiniteMeasure A.variation := ⟨(hW k A) ▸ h⟩
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hC (k : Fin (r+1)) :
      Tendsto (fun N => VectorMeasure.etvDist (X N k) (U k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hCut k) (fun _ => zero_le)
      (fun _ => etvDist_map_le_of_measurable _ (measurable_const_smul _) _ _)
  have hLimit := TwoRun.selectedAuxiliaryOrdinaryTuple_kinetic_tendsto_atRatio P i z hz 0 hf he β
    (fun _ _ => []) (by simp) U (fun κ _ k => by simpa only [pow_zero, inv_one, one_smul] using hVary κ k)
  have hPeriod : ∃ v : ℂ, Tendsto (fun B => selectedAuxiliaryBareWordKineticRead D B z β U)
      (comap Subtype.val atTop) (𝓝 v) := ⟨_, hLimit⟩
  obtain ⟨v,hPeriod⟩ := hPeriod
  refine ⟨fun B => selectedAuxiliaryBareWordKineticRead D B z β U, v, ?_, hPeriod⟩
  intro B
  let T := c/2 * B.val
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) B.property⟩
  have h := kineticCumulant_tendsto_of_coords Q c B.val Z z (by linarith) hZ
    (fun N k => nativeSuccessorPairedJetWord c B.val T a (β k) (fun _ => []) (X N k))
    (fun k => nativeSuccessorPairedJetWord c B.val T a (β k) (fun _ => []) (U k))
    (fun k u => bareWord_coord_tendsto_of_etvDist c B.val T a (β k) u
      (fun N => X N k) (U k) (fun N => hFin N k) (hC k))
  simpa only [selectedAuxiliaryBareWordKineticRead, centeredCumulantTest_apply, c, Q, T, a] using
    h.const_mul (((r+1).factorial : ℂ)⁻¹)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
