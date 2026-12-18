-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePlaneJetSum
public import TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.RG.RouteBReferenceSeedProjection

/-! # Replacement of the signed leaf reads in a connected allocation -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference GMT20Parameters

namespace TiltedIsing.Impl.Reference.Packet7R1

private theorem slotCharge_sum {n : ℕ} {f : Fin n → ℕ}
    (v : Fin n) (x : Σ u, Fin (f u)) (a : ReferenceSamplingPlane) :
    (∑ l : Fin (f v), if x = ⟨v,l⟩ then a else 0) = if x.1 = v then a else 0 := by
  classical
  rcases x with ⟨u,l⟩
  by_cases h : u = v
  · subst u
    simp
  · have hne (i : Fin (f v)) : (⟨u,l⟩ : Σ u, Fin (f u)) ≠ ⟨v,i⟩ :=
      fun he => h (congrArg Sigma.fst he)
    simp [hne, h]

/-- At every vertex of a connected Wick matching, the routed field
and source slot momenta sum to zero for a neutral retained word. -/
theorem routeB_planeLegMomentum_sum_eq_zero
    {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (slot : Fin m → Σ i, Fin (src i)) (σ : Equiv.Perm (Fin q)) (root : Fin (r+1))
    (b w : Fin q → Fin (r+1))
    (hb : ∀ i, b i = (pick (.inl i)).1) (hw : ∀ i, w i = (pick (.inr (.inl i))).1)
    (hc : (diracWickContractionGraph b w σ).reachableSetoid = ⊤)
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) (hκ : ∑ i, κ i = 0) :
    let G := diracWickConnectedIncidence root b w σ hc
    ∀ k v, ∑ l, planeLegMomentum pick slot σ
      (G.routeMomenta (retainedCharge (retainedVertex pick slot) κ) k) κ v l = 0 := by
  classical
  intro G k v
  let a := retainedCharge (retainedVertex pick slot) κ
  let p := G.routeMomenta a k
  let F := Sum.elim (fun i => p (σ.symm i))
    (Sum.elim (fun e => -p e) (fun i => κ (.inl i)))
  have hfield :
      (∑ i : Fin (f v), F (pick.symm ⟨v,i⟩)) = ∑ i, if (pick i).1 = v then F i else 0 := by
    let T (x : Σ u, Fin (f u)) := if x.1 = v then F (pick.symm x) else 0
    rw [Fintype.sum_equiv pick (fun i => if (pick i).1 = v then F i else 0) T
      (fun i => by simp [T])]
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single v]
    · simp [T]
    · intro u _ hu
      simp [T, hu]
    · simp
  have hsource :
      (∑ l : Fin (src v), ∑ i, if slot i = ⟨v,l⟩ then κ (.inr i) else 0) =
        ∑ i, if (slot i).1 = v then κ (.inr i) else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => slotCharge_sum v (slot i) (κ (.inr i))
  have hblack :
      (∑ i, if (pick (.inl i)).1 = v then p (σ.symm i) else 0) =
        ∑ i, if (pick (.inl (σ i))).1 = v then p i else 0 := by
    exact Fintype.sum_equiv σ.symm _ _ (fun i => by simp)
  have hNeutral : ∑ u, a u = 0 := (retainedCharge_sum _ κ).trans hκ
  have hLocal : a v + G.momentumDivergence p v = 0 := by
    by_cases h : v = G.root
    · subst v
      exact G.routeMomenta_conserves_root a k hNeutral
    · exact G.routeMomenta_conserves a k v h
  rw [Fintype.sum_sum_type]
  change (∑ i : Fin (f v), F (pick.symm ⟨v,i⟩)) +
    (∑ l : Fin (src v), ∑ i, if slot i = ⟨v,l⟩ then κ (.inr i) else 0) = 0
  rw [hfield, hsource, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [F, Sum.elim_inl, Sum.elim_inr]
  rw [hblack]
  refine Eq.trans ?_ hLocal
  simp only [a, retainedCharge, Fintype.sum_sum_type, retainedVertex, Sum.elim_inl, Sum.elim_inr,
    DiracConnectedIncidence.momentumDivergence, G, diracWickConnectedIncidence, Function.comp_apply,
    hb, hw]
  simp only [sub_eq_add_neg, neg_ite, neg_zero, Finset.sum_add_distrib]
  abel

/-- The grouped scalar matching depends on the signed jet sum at each
incoming vertex on the support of the shell lines. The allocation keeps
the source momenta in the same slots in both reads. -/
theorem routeB_planeScalarMatching_sumJets_eq_of_leafReads
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {r q m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+0))
    (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ i, Fin (f i)) (root : Fin (r+1))
    (χ ψ : Fin q → Bool) (slot : Fin m → Σ i, Fin (src i))
    (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hm : ∀ e, χ (σ e) = ψ e)
    (U V : ∀ v, (Fin (f v) → JetMultiIndex) →
      VectorMeasure ((Fin (f v) ⊕ Fin (src v)) → ℝ × ℝ) ℂ)
    [∀ v δ, IsFiniteMeasure (U v δ).variation] [∀ v δ, IsFiniteMeasure (V v δ).variation]
    (dirs : ∀ v, (Fin (f v) → JetMultiIndex) → Fin (f v) → List (Fin 2)) :
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let P := packet7C3Parameters D
    let p := G.routeMomenta (retainedCharge (retainedVertex pick slot) κ)
    let μ k v := planeLegMomentum pick slot σ (p k) κ v
    let line k e := P.shellMultiplier (packet7InitialRadius D) j (nativeStepRatio D g j)
      (if χ (σ e) then 1 else -1) (P.chartInv (referenceWickAngularMomentum (p k e)))
    (∀ k, (∏ e, line k e) ≠ 0 → ∀ v,
      (∑ δ : Fin (f v) → JetMultiIndex,
        planeLeafSymbolTerm P (planeHalf_pos D) (U v δ) (dirs v δ) (μ k v)) =
      ∑ δ : Fin (f v) → JetMultiIndex,
        planeLeafSymbolTerm P (planeHalf_pos D) (V v δ) (dirs v δ) (μ k v)) →
    (∑ δ : (v : Fin (r+1)) → Fin (f v) → JetMultiIndex,
      planeRoutedReadoutTerm D g j A pick root χ ψ (fun v => dirs v (δ v)) slot
        (fun v => U v (δ v)) κ σ) =
    ∑ δ : (v : Fin (r+1)) → Fin (f v) → JetMultiIndex,
      planeRoutedReadoutTerm D g j A pick root χ ψ (fun v => dirs v (δ v)) slot
        (fun v => V v (δ v)) κ σ := by
  intro G P p μ line hRead
  rw [packet9RouteB_planeScalarMatching_sumJets D g j hz A pick root χ ψ slot κ σ hc hm U dirs,
    packet9RouteB_planeScalarMatching_sumJets D g j hz A pick root χ ψ slot κ σ hc hm V dirs]
  congr 3
  apply integral_congr_ae
  filter_upwards with k
  change (∏ e, line k e) * _ = (∏ e, line k e) * _
  by_cases h : (∏ e, line k e) = 0
  · simp [h]
  · exact congrArg ((∏ e, line k e) * ·) (Finset.prod_congr rfl fun v _ => hRead k h v)

end TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1

/-- Project the ordered fields into the exterior convention used by the
routed Wick matching. The field permutation fixes each source position
and its allocated colour. -/
@[expose] noncomputable def routeB_projectedReceivingWord
    (B : SelectedPlaneWords) {f m : ℕ} (β : ReceiverLegs f) (col : Fin m → Fin 3) : VM f m :=
  ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
    (B f m (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
      (fun x => x ∘ Sum.map π.symm id)

private theorem projectedReceivingWord_finite
    (B : SelectedPlaneWords) {f m : ℕ} (β : ReceiverLegs f) (col : Fin m → Fin 3)
    (hB : ∀ γ : ReceiverLegs f, IsFiniteMeasure (B f m γ col).variation) :
    IsFiniteMeasure (routeB_projectedReceivingWord B β col).variation := by
  let M (π : Equiv.Perm (Fin f)) : VM f m :=
    (B f m (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
      (fun x => x ∘ Sum.map π.symm id)
  letI (π : Equiv.Perm (Fin f)) : IsFiniteMeasure (M π).variation := by
    letI := hB (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2))
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  let term (π : Equiv.Perm (Fin f)) := ((π.sign : ℂ) / (f.factorial : ℂ)) • M π
  letI (π : Equiv.Perm (Fin f)) : IsFiniteMeasure (term π).variation := by
    dsimp only [term]
    rw [VectorMeasure.variation_smul]
    infer_instance
  change IsFiniteMeasure (∑ π, term π).variation
  exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ _)

/-- Agreement of the exterior receiver actions propagates through one
connected matching after summing the projected field jets. Both projections
use the same ordered source allocation and the same shell lines. -/
theorem routeB_planeScalarMatching_projected_eq_of_receiverActions
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {r q m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+0))
    (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ i, Fin (f i)) (root : Fin (r+1))
    (χ ψ : Fin q → Bool) (slot : Fin m → Σ i, Fin (src i))
    (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hm : ∀ e, χ (σ e) = ψ e)
    (X Y : SelectedPlaneWords) (col : ∀ v, Fin (src v) → Fin 3)
    (χF τF : ∀ v, Fin (f v) → Bool)
    (hX : ∀ v (β : ReceiverLegs (f v)), IsFiniteMeasure (X (f v) (src v) β (col v)).variation)
    (hY : ∀ v (β : ReceiverLegs (f v)), IsFiniteMeasure (Y (f v) (src v) β (col v)).variation) :
    let β v (δ : Fin (f v) → JetMultiIndex) l := ((χF v l, τF v l), δ l)
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let P := packet7C3Parameters D
    let p := G.routeMomenta (retainedCharge (retainedVertex pick slot) κ)
    let μ k v := planeLegMomentum pick slot σ (p k) κ v
    let line k e := P.shellMultiplier (packet7InitialRadius D) j (nativeStepRatio D g j)
      (if χ (σ e) then 1 else -1) (P.chartInv (referenceWickAngularMomentum (p k e)))
    (∀ k, (∏ e, line k e) ≠ 0 → ∀ v,
      receiverAction D X (col v) (fun l => (χF v l, !τF v l)) (μ k v) =
        receiverAction D Y (col v) (fun l => (χF v l, !τF v l)) (μ k v)) →
    let read (B : SelectedPlaneWords) :=
      ∑ δ : (v : Fin (r+1)) → Fin (f v) → JetMultiIndex,
        planeRoutedReadoutTerm D g j A pick root χ ψ
          (fun v => selectedPlaneDirections ∘ β v (δ v)) slot
          (fun v => routeB_projectedReceivingWord B (β v (δ v)) (col v)) κ σ
    read X = read Y := by
  intro β G P p μ line hRead read
  let UX v δ := routeB_projectedReceivingWord X (β v δ) (col v)
  let UY v δ := routeB_projectedReceivingWord Y (β v δ) (col v)
  letI (v) (δ) : IsFiniteMeasure (UX v δ).variation :=
    projectedReceivingWord_finite X (β v δ) (col v) (hX v)
  letI (v) (δ) : IsFiniteMeasure (UY v δ).variation :=
    projectedReceivingWord_finite Y (β v δ) (col v) (hY v)
  apply routeB_planeScalarMatching_sumJets_eq_of_leafReads D g j hz A pick root χ ψ slot κ σ hc hm
    UX UY (fun v δ => selectedPlaneDirections ∘ β v δ)
  intro k hk v
  have hx := packet9RouteBReference_projectedSeedLeaf_eq_receiverAction D X
    (col v) (χF v) (τF v) (μ k v) (hX v)
  have hy := packet9RouteBReference_projectedSeedLeaf_eq_receiverAction D Y
    (col v) (χF v) (τF v) (μ k v) (hY v)
  change (∑ δ, receiverLeaf D (UX v δ) (selectedPlaneDirections ∘ β v δ) (μ k v)) =
    ∑ δ, receiverLeaf D (UY v δ) (selectedPlaneDirections ∘ β v δ) (μ k v)
  exact hx.trans ((congrArg (((f v).factorial : ℂ)⁻¹ * ·) (hRead k hk v)).trans hy.symm)

/-- A neutral exterior word permits the conserved receiving action at every
vertex of the grouped successor. The line-support hypothesis is checked
against the actual routed shell multiplier. -/
theorem routeB_planeScalarMatching_projected_eq_of_conservingReceiverActions
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    {r q m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+0))
    (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ i, Fin (f i)) (root : Fin (r+1))
    (χ ψ : Fin q → Bool) (slot : Fin m → Σ i, Fin (src i))
    (κ : Fin 0 ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hb : ∀ i, A.blackVertex i = (pick (.inl i)).1)
    (hw : ∀ i, A.whiteVertex i = (pick (.inr (.inl i))).1)
    (hm : ∀ e, χ (σ e) = ψ e) (hκ : ∑ a, κ a = 0)
    (X Y : SelectedPlaneWords) (col : ∀ v, Fin (src v) → Fin 3)
    (χF τF : ∀ v, Fin (f v) → Bool)
    (hX : ∀ v (β : ReceiverLegs (f v)), IsFiniteMeasure (X (f v) (src v) β (col v)).variation)
    (hY : ∀ v (β : ReceiverLegs (f v)), IsFiniteMeasure (Y (f v) (src v) β (col v)).variation) :
    let β v (δ : Fin (f v) → JetMultiIndex) l := ((χF v l, τF v l), δ l)
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let P := packet7C3Parameters D
    let p := G.routeMomenta (retainedCharge (retainedVertex pick slot) κ)
    let μ k v := planeLegMomentum pick slot σ (p k) κ v
    let line k e := P.shellMultiplier (packet7InitialRadius D) j (nativeStepRatio D g j)
      (if χ (σ e) then 1 else -1) (P.chartInv (referenceWickAngularMomentum (p k e)))
    (∀ k, (∏ e, line k e) ≠ 0 → ∀ v, (∑ l, μ k v l) = 0 →
      receiverAction D X (col v) (fun l => (χF v l, !τF v l)) (μ k v) =
        receiverAction D Y (col v) (fun l => (χF v l, !τF v l)) (μ k v)) →
    let read (B : SelectedPlaneWords) :=
      ∑ δ : (v : Fin (r+1)) → Fin (f v) → JetMultiIndex,
        planeRoutedReadoutTerm D g j A pick root χ ψ
          (fun v => selectedPlaneDirections ∘ β v (δ v)) slot
          (fun v => routeB_projectedReceivingWord B (β v (δ v)) (col v)) κ σ
    read X = read Y := by
  intro β G P p μ line hRead
  apply routeB_planeScalarMatching_projected_eq_of_receiverActions D g j hz A pick root χ ψ
    slot κ σ hc hm X Y col χF τF hX hY
  intro k hk v
  exact hRead k hk v
    (routeB_planeLegMomentum_sum_eq_zero pick slot σ root A.blackVertex A.whiteVertex hb hw hc κ hκ k v)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
