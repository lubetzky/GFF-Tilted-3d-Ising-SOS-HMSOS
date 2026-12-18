-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceAllocatedFieldHistories
public import TiltedIsing.Impl.RG.RouteBReferenceFourierRootReserve

/-! # Absolute Fourier exchange at a contracted lattice field root -/

public section

open TiltedIsing.Impl.Reference
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- A branching root has a joint absolute series over the genuine
retained Fourier tuples, owner maps, retained permutations and Wick
histories. The sector envelope pays for all of these indices together. -/
theorem packet9RouteB_allocatedFieldFourier_of_finiteSectors
    {p₀ : Fin 2 → ℝ × ℝ} {G : JetKernelOneStepPairingData p₀}
    {κ s Ci Cg Cp ρ x K : ℝ}
    (hG : SourceMergerRowBounds (sourceRGRescaledPairing G s) κ s Ci Cg Cp)
    (hκ : 0 ≤ κ) (hCi : 0 ≤ Ci) (hCg : 0 < Cg) (hρ : 0 < ρ)
    (hGram : 4*(Real.sqrt Cg / ρ) ≤ 1/4) (hx : 2*(Ci/Cg)*x < 1) (hK : 1 ≤ K)
    (U : SourceWord → Raw)
    (hU : ∀ (v : Pt) w n a z,
      ‖U (w.map (fun e => (e.1 + selectedPatchFourierCoord v,e.2))) n a
        (fun j => z j + v)‖ = ‖U w n a z‖)
    (hSector : ∀ {m : ℕ} (col : Fin m → Fin 3), Summable (correctionSectorRow U col κ ρ s))
    (hOrd : (∑' z, correctionSectorRow U (Fin.elim0 : Fin 0 → Fin 3) κ ρ s z) < x)
    {r m : ℕ} (d : JetKernelOneStepColorDatum (r+2)) (col : Fin m → Fin 3)
    (α : Fin d.external → Fin 4) (p : Fin d.external → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (hBox : ∀ i j, |jetMomentumCoordinate (p i) j| ≤ K*s) :
    let root : OrderedFieldRoot := .inr (.inr ⟨r,d⟩)
    let I := (Fin d.external → JetMultiIndex) × RGAnchoredPositionTuple (d.external+m-1)
    let slots := nativeUVC3LatticeSlots d.external m d.nonconstant
    let y (i : I) := i.2.val ∘ slots.symm
    let e (i : I) := List.ofFn (fun l => (selectedPatchFourierCoord (y i (.inr l)), col l))
    let a (i : I) := fun l => (α l,i.1 l)
    let test (i : I) := (jetSymbolPhase α p (y i ∘ Sum.inl) * jetWordMultiplier α i.1 p) *
      ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (y i (.inr l)))
    let row (v : Σ i : I, RouteBAllocatedFieldHistory d (e i)) :=
      routeBAllocatedFieldHistoryRow G d U (e v.1) (a v.1) (y v.1 ∘ Sum.inl) v.2 * test v.1
    Summable (fun v => ‖row v‖) ∧
      HasSum (fun i => orderedFieldRoot G U (e i) root d.external (a i) (y i ∘ Sum.inl) * test i)
        (∑' v, row v) := by
  intro root I slots y e a test row
  have hMass := (packet9RouteB_fourierEnvelopeMass_of_finiteSectors
    hG hκ hCi hCg hρ hGram hx hK U hU hSector hOrd d.nonconstant col α p η hBox).prod_symm.prod_factor root
  have hEach (i : I) :=
    packet9RouteB_allocatedFieldHistories_of_relativeSectors hG hρ U hU hSector d (e i)
      (a i) (y i ∘ Sum.inl)
  have hAbs : Summable (fun v => ‖row v‖) := by
    apply (summable_sigma_of_nonneg (fun v => norm_nonneg (row v))).2
    refine ⟨fun i => ?_, ?_⟩
    · simpa only [row, norm_mul] using (hEach i).1.mul_right ‖test i‖
    · refine hMass.congr fun i => ?_
      change vacuumPlanarCorrectionRootEnvelope G U (e i) d.external (a i)
        (y i ∘ Sum.inl) root * ‖test i‖ =
        ∑' t, ‖routeBAllocatedFieldHistoryRow G d U (e i) (a i) (y i ∘ Sum.inl) t * test i‖
      simp only [norm_mul, tsum_mul_right, (hEach i).2.2]
      rfl
  refine ⟨hAbs, hAbs.of_norm.hasSum.sigma fun i => ?_⟩
  exact (hEach i).2.1.mul_right (test i)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
