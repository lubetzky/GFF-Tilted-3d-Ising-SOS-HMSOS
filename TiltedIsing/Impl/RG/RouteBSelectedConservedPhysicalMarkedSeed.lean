-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedConservedMarkedSeed
public import TiltedIsing.Impl.RG.RouteBSelectedScalarProfileMatching
import TiltedIsing.Impl.RG.RouteBSelectedAllOrderSeedColour

/-! # Conserved physical marked leaves at depth zero -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

/-- The pinned identity of the chirality-basis table supplies the signed
conserved leaf comparison at depth zero in positive source degree. -/
theorem routeB_conservedPhysicalMarkedSeed_eq_of_pinnedPlane
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hV : V.PinnedViaUV D)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤)
    (Y : SelectedPlaneWords) {f m : ℕ} (hf : 2 ≤ f) (he : Even f) (hm : 0 < m)
    (hPinned : ∀ c' : Fin 3 → Fin 2 → ℂ,
      (fun r χ => if r = packet9MarkedChiralityColour χ then (1 : ℂ) else 0) =
        packet9ChiralityTransport D c' →
      ∀ β col, Y f m β col =
        prepared D g 0 (packet9RouteBReferencePlaneSeed D g c' V hfin) f m β col)
    (α : Fin f → Bool × Bool) (col : Fin m → Fin 3)
    (μ : Slots f m → ReferenceSamplingPlane) (hμ : ∑ l, μ l = 0) :
    let B := prepared D g 0 (packet9RouteBReferencePlaneSeed D g c V hfin)
    let X := routeBScalarCoupledWords Y (packet9ChiralityTransport D c)
    let P := packet7C3Parameters D
    let β (δ : Fin f → JetMultiIndex) (l : Fin f) : SelectedPlaneLeg := (α l, δ l)
    (∑ δ, planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0)
      P (planeHalf_pos D) (X f m (β δ) col) (selectedPlaneDirections ∘ β δ) μ) =
    (-1 : ℂ)^m *
      ∑ δ, planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => m) (v := 0)
        P (planeHalf_pos D) (routeB_projectedReceivingWord B (β δ) col)
        (selectedPlaneDirections ∘ β δ) μ := by
  classical
  intro B X P β
  let basis (r : Fin 3) (l : Fin 2) : ℂ :=
    if r = packet9MarkedChiralityColour (packet9FlavorChirality D l) then 1 else 0
  have hBasis : (fun r χ => if r = packet9MarkedChiralityColour χ then (1 : ℂ) else 0) =
      packet9ChiralityTransport D basis := by
    funext r χ
    obtain ⟨l, hl⟩ := (packet9FlavorChiralityEquiv D).surjective χ
    rw [packet9FlavorChiralityEquiv_apply] at hl
    rw [← hl, packet9ChiralityTransport_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro δ _
  have hWord : X f m (β δ) col = B f m (β δ) col := by
    unfold X routeBScalarCoupledWords
    simp only [hPinned basis hBasis]
    exact (routeB_preparedPlaneSeed_eq_chiralityBasisSum D g c V hfin hf he hm (β δ) col).symm
  rw [hWord]
  exact routeB_conservedMarkedSeed_eq_signedProjectedLeaf D g c V hV hfin hf he hm (β δ) col μ hμ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
