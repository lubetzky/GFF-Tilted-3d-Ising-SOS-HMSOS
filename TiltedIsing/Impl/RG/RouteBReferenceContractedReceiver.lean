-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeReceivingGrouping
public import TiltedIsing.Impl.RG.RouteBReferenceGeneratedConservedCuts
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.Reference.PlanePrescribedDilation

/-! # Derivative counts in the full contracted receiver -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem ordinaryCut_coefficient_directionPerm
    {r : ℕ} {f : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (K : NativePositionRetainedSubset f β) (d e : ∀ i, Fin (f i) → List (Fin 2))
    (h : ∀ i k, (d i k).Perm (e i k)) (Y : ∀ i, VM (f i) 0) :
    let G := nativePositionShellGeometryP D g j
    K.coefficient G 0 d (noSource r) Y (fun _ => 1) ((r+1 : ℂ)⁻¹) =
      K.coefficient G 0 e (noSource r) Y (fun _ => 1) ((r+1 : ℂ)⁻¹) := by
  intro G
  have hCov {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ)
      (b c b' c' : Fin q → List (Fin 2))
      (hb : ∀ i, (b i).Perm (b' i)) (hc : ∀ i, (c i).Perm (c' i)) :
      G.covariance χ ψ u v b c = G.covariance χ ψ u v b' c' := by
    ext i k
    change nativeSquarePlanarPlacementCovariance D g j χ ψ u v b c i k =
      nativeSquarePlanarPlacementCovariance D g j χ ψ u v b' c' i k
    simp only [← nativeSquarePlanarPlacementCovarianceAtRatio_generated,
      nativeSquarePlanarPlacementCovarianceAtRatio, Matrix.of_apply, (hb i).length_eq, (hc k).length_eq,
      (List.perm_iff_count.mp (hb i)) 0, (List.perm_iff_count.mp (hb i)) 1,
      (List.perm_iff_count.mp (hc k)) 0, (List.perm_iff_count.mp (hc k)) 1]
  unfold NativePositionRetainedSubset.coefficient
  apply Finset.sum_congr rfl
  intro H _
  unfold nativePositionPlacedHistoryRow nativePositionConnectedHistoryRow
  dsimp only
  simp only [hCov _ _ _ _ _ _ _ _ (fun _ => h _ _) (fun _ => h _ _)]

private theorem ordinaryReceiverRemainder_directionPerm
    {f : ℕ} (D : AdaptedInfraredCutoffData) (d e : Fin f → List (Fin 2))
    (h : ∀ k, (d k).Perm (e k)) (Y : VM f 0) (q : Slots f 0 → Plane) :
    receiverLeaf D Y d q - receiverLocal D d Y q =
      receiverLeaf D Y e q - receiverLocal D e Y q := by
  have hProd :
      (∏ k : Fin f, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        (q (.inl k)) (d k)) =
      ∏ k : Fin f, planeDerivFactor (packet7C3Parameters D) (packet7C3PositionScale_pos D)
        (q (.inl k)) (e k) := by
    refine Finset.prod_congr rfl (fun k _ => ?_)
    rw [planeDerivFactor_eq, planeDerivFactor_eq]
    simp only [(List.perm_iff_count.mp (h k)) 0, (List.perm_iff_count.mp (h k)) 1]
  have hOrder : ordinaryJetOrder d = ordinaryJetOrder e :=
    Finset.sum_congr rfl (fun k _ => (h k).length_eq)
  simp only [receiverLeaf, planeLeafSymbolTerm, hProd, receiverLocal, planeTrimLocal, hOrder]

/-- The term over a tuple of native parents is the same contracted
Fourier remainder evaluated with their grouped derivative counts.
The cutoff geometry and rooted coefficient are common to both reads. -/
theorem packet9RouteB_parentCutRemainder_eq_native
    {I : Fin 2 → Type*} (L : NativePositionWordLabels I) (Y : NativePositionWords L)
    (hd : ∀ t k, (L.directions 0 t k).length ≤ 2)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {r : ℕ} (t : Fin (r+1) → I 0) :
    let p := nativePositionGroupedWordIndex L hd ∘ t
    ∀ b : FiniteWindowPositiveCut p,
    let K := finiteWindowGroupedCut p b
    let d (i : Fin (r+1)) := selectedPlaneDirections ∘ (p i).2
    let e (i : Fin (r+1)) := L.directions 0 (t i)
    let β (l : Fin K.degree) : SelectedPlaneLeg :=
      let a := K.pick (.inr (.inr l))
      (p a.1).2 a.2
    let A (dirs : ∀ i, Fin (L.degree 0 (t i)) → List (Fin 2)) :=
      K.coefficient (nativePositionShellGeometryP D g j) 0 dirs (noSource r)
        (fun i => Y 0 (t i)) (fun _ => 1) ((r+1 : ℂ)⁻¹)
    ∀ (α : Fin K.degree → Bool × Bool) (μ : Slots K.degree 0 → Plane),
      receiverAlt α μ (fun γ q => if γ = β then
        receiverLeaf D (A d) (selectedPlaneDirections ∘ β) q -
          receiverLocal D (selectedPlaneDirections ∘ β) (A d) q else 0) =
      receiverAlt α μ (fun γ q => if γ = β then
        receiverLeaf D (A e) (K.directions e) q -
          receiverLocal D (K.directions e) (A e) q else 0) := by
  intro p b K d e β A α μ
  have h (i k) : (d i k).Perm (e i k) :=
    List.perm_iff_count.mpr (receiverJet_counts _ _ (hd (t i) k))
  have hA : A d = A e := ordinaryCut_coefficient_directionPerm D g j K d e h (fun i => Y 0 (t i))
  rw [hA]
  apply congrArg (receiverAlt α μ)
  funext γ q
  by_cases hγ : γ = β
  · simp only [ite_eq_left hγ]
    exact ordinaryReceiverRemainder_directionPerm D _ _ (fun k => h _ _) (A e) q
  · simp only [ite_eq_right hγ]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
