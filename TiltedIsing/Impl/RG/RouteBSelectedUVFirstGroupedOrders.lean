-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRestoredLogOrdersFromSelected
import all TiltedIsing.Impl.RG.FiniteWindowMarkedPeriodTestBounds
import TiltedIsing.Impl.RG.FiniteWindowMarkedPeriodTestLimit

/-! # Grouped scalar fibres for the restored UV-first orders -/

public section

open Filter MeasureTheory TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1

/-- A group fixes the child degrees and the owner of each ordered
source slot. The local field permutations and matchings stay in the sum. -/
@[expose] def routeBMarkedScalarAllocation {m : ℕ}
    (d : SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) :
    Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin m → Fin (r+1)) :=
  ⟨d.r, d.fields, fun i => (d.sourceSlots i).1⟩

/-- One physical signed history, with the original chirality indicator,
pin and transported test of the logarithmic order. -/
@[expose] noncomputable def routeBMarkedTestedPlaneHistory
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ} (anchor : Fin m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ)
    (Y : SelectedPlaneWords) (o : Packet9MarkedOccurrence m) : ℂ :=
  ∫ᵛ x, (if o.2.1 = packet9MarkedChiralityColour ∘ o.1 then
    packet9MarkedPlaneTest D anchor J o.1 x else 0) ∂[ContinuousLinearMap.mul ℝ ℂ;
    packet9MarkedPlaneOccurrence D g anchor j Y o]

private theorem summable_testedPlaneHistory
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ} (anchor : Fin m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) {band : ℝ}
    (hJ : Packet9FourierSupportedIn band J) (j : ℕ) (Y : SelectedPlaneWords)
    (hMass : (∑' o : Packet9MarkedOccurrence m,
      (packet9MarkedPlaneOccurrence D g anchor j Y o).variation Set.univ) < ⊤) :
    Summable (fun o => ‖routeBMarkedTestedPlaneHistory D g anchor J j Y o‖) := by
  let ν := packet9MarkedPlaneOccurrence D g anchor j Y
  let p (o : Packet9MarkedOccurrence m) := (ν o).variation Set.univ
  let test (o : Packet9MarkedOccurrence m) (x : Pos 0 m) :=
    if o.2.1 = packet9MarkedChiralityColour ∘ o.1 then
      packet9MarkedPlaneTest D anchor J o.1 x else 0
  obtain ⟨C,hC,hTests⟩ := packet9MarkedPeriodTest_eventually_bounded_measurable D anchor J hJ
  have hBound (o : Packet9MarkedOccurrence m) (x : Pos 0 m) : ‖test o x‖ ≤ C := by
    by_cases h : o.2.1 = packet9MarkedChiralityColour ∘ o.1
    · simp only [test, ite_eq_left h]
      exact le_of_tendsto
        (packet9MarkedPeriodTest_tendsto D anchor J o.1
          (fun i => markedProfileFourier_compact hJ i (o.1 i)) x).norm
        (hTests.mono fun _ hL => (hL o.1).2 x)
    · simp only [test, ite_eq_right h, norm_zero]
      exact hC
  have hp : Summable (fun o => (C * ‖ContinuousLinearMap.mul ℝ ℂ‖) * (p o).toReal) :=
    (ENNReal.summable_toReal hMass.ne).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun o => ?_) hp
  let : IsFiniteMeasure (ν o).variation := ⟨(ENNReal.le_tsum o).trans_lt hMass⟩
  exact VectorMeasure.norm_integral_le_of_norm_le_const (ae_of_all _ (hBound o))

private theorem tsum_by_allocation {A K : Type*} (key : A → K) (f : A → ℂ) (hf : Summable f) :
    (∑' o, f o) = ∑' k, ∑' o : {o // key o = k}, f o.val :=
  (hf.hasSum.tsum_fiberwise key).tsum_eq.symm

private theorem tendsto_testedOrder_of_regroupedAllocations
    {m : ℕ} (periodOrder : ℝ → ℕ → ℂ)
    (readPhysical : Packet9MarkedOccurrence (m+1) → ℂ)
    (tested : ((Fin (m+1) → Fin 3) ×
      SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)) → ℂ) :
    let PhysicalOrder (n : ℕ) := {o : Packet9MarkedOccurrence (m+1) // o.2.2.1.r + 1 = n}
    let TestedOrder (n : ℕ) := {o : (Fin (m+1) → Fin 3) ×
      SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) // o.2.r + 1 = n}
    Summable readPhysical →
    (hTestedMass : Summable (fun o => ‖tested o‖)) →
    (hRegroup : ∀ n, 0 < n →
      ∀ key : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin (m+1) → Fin (r+1)),
        Summable (fun o : {o : PhysicalOrder n // routeBMarkedScalarAllocation o.val.2.2.1 = key} =>
          readPhysical o.val.val) →
        (∑' o : {o : PhysicalOrder n // routeBMarkedScalarAllocation o.val.2.2.1 = key},
          readPhysical o.val.val) =
        ∑' o : {o : TestedOrder n // routeBMarkedScalarAllocation o.val.2 = key},
          tested o.val.val) →
    (∀ n, Tendsto (fun L : ℝ => periodOrder L n) atTop
      (𝓝 (∑' o : PhysicalOrder n, readPhysical o.val))) →
    ∀ n, Tendsto (fun L : ℝ => periodOrder L n) atTop
      (𝓝 (∑' o : TestedOrder n, tested o.val)) := by
  intro PhysicalOrder TestedOrder hPhysicalMass hTestedMass hRegroup hPeriod
  intro n
  have hOrder : (∑' o : PhysicalOrder n, readPhysical o.val) =
      ∑' o : TestedOrder n, tested o.val := by
    by_cases hn : 0 < n
    · let physicalKey (o : PhysicalOrder n) := routeBMarkedScalarAllocation o.val.2.2.1
      let testedKey (o : TestedOrder n) := routeBMarkedScalarAllocation o.val.2
      calc
        (∑' o : PhysicalOrder n, readPhysical o.val) =
            ∑' key, ∑' o : {o // physicalKey o = key}, readPhysical o.val.val :=
          tsum_by_allocation physicalKey (fun o => readPhysical o.val)
            (hPhysicalMass.comp_injective Subtype.val_injective)
        _ = ∑' key, ∑' o : {o // testedKey o = key}, tested o.val.val :=
          tsum_congr fun key => hRegroup n hn key
            (hPhysicalMass.comp_injective (Subtype.val_injective.comp Subtype.val_injective))
        _ = ∑' o : TestedOrder n, tested o.val :=
          (tsum_by_allocation testedKey (fun o => tested o.val)
            (hTestedMass.of_norm.comp_injective Subtype.val_injective)).symm
    · have hn' : n = 0 := Nat.eq_zero_of_not_pos hn
      let : IsEmpty (PhysicalOrder n) :=
        ⟨fun o => Nat.succ_ne_zero _ (o.property.trans hn')⟩
      let : IsEmpty (TestedOrder n) :=
        ⟨fun o => Nat.succ_ne_zero _ (o.property.trans hn')⟩
      rw [tsum_empty, tsum_empty]
  exact hOrder ▸ hPeriod n

/-- The priced physical rows supply the fixed-period reads. Equality of
the signed sums over each complete allocation of a positive order then
supplies the outer order limits for the restored L4 receiver. -/
theorem routeB_selectedUVFirstOrders_of_regroupedScalarAllocations
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hPhysical : RouteBPhysicalLogOrdersWithPlaneVariationOn P d Z)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (hg : |g| < d)
    (j m : ℕ) (T : State) (c : Fin 3 → Fin 2 → ℂ)
    (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+) (band : ℝ) :
    let D := packet7C3SelectedChart P i
    let J := fun l ω => packet9TransportedSourceR (packet9ChiralityTransport D c) (a l) k ω
    let U := routeBReceiverAlternated (prepared D g j (T j))
    let hOrders := hPhysical i g hg j (m+1) (Nat.succ_pos m)
    let V := hOrders.choose
    let Y := hOrders.choose_spec.choose
    let anchor : Fin (m+1) := ⟨m, Nat.lt_succ_self m⟩
    let periodOrder := routeBMarkedTestedPeriodOrder D anchor J j (Z i g j) V
    let readPhysical := routeBMarkedTestedPlaneHistory D g anchor J j Y
    let tested := routeBTestedPlaneOccurrence D g j U a k
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let logOrder (L : ℝ) (hL : 0 < L) (N n : ℕ) :=
      gmt20MixedDerivative (routeBWindowShellLogOrder ⟨D,L,hL,N⟩ g F j n)
    let PhysicalOrder (n : ℕ) := {o : Packet9MarkedOccurrence (m+1) // o.2.2.1.r + 1 = n}
    let TestedOrder (n : ℕ) := {o : (Fin (m+1) → Fin 3) ×
      SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) // o.2.r + 1 = n}
    (hJ : Packet9FourierSupportedIn band J) →
    (hTestedMass : Summable (fun o => ‖tested o‖)) →
    (hRegroup : ∀ n, 0 < n →
      ∀ key : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin (m+1) → Fin (r+1)),
        (∑' o : {o : PhysicalOrder n // routeBMarkedScalarAllocation o.val.2.2.1 = key},
          readPhysical o.val.val) =
        ∑' o : {o : TestedOrder n // routeBMarkedScalarAllocation o.val.2 = key},
          tested o.val.val) →
    (∃ δ B : ℝ, Packet9SignedShellUniformRatioBall D g J j δ B ∧
      ∃ bound : ℕ → ℝ, Summable bound ∧
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          (∀ᶠ N in atTop,
            HasSum (logOrder L hL N) (gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) ∧
            ∀ n, ‖logOrder L hL N n‖ ≤ bound n) ∧
          (∀ n, Tendsto (fun N => logOrder L hL N n) atTop (𝓝 (periodOrder L n))) ∧
          Tendsto (fun N => gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) atTop
            (𝓝 (gmt20MixedDerivative (packet9MarkedCutoffFreeShell D g (Z i g) J j L)))) ∧
    ∀ n, Tendsto (fun L : ℝ => periodOrder L n) atTop
      (𝓝 (∑' o : TestedOrder n, tested o.val)) := by
  intro D J U hOrders V Y anchor periodOrder readPhysical tested F logOrder
    PhysicalOrder TestedOrder hJ hTestedMass hRegroup
  have hChoice := hOrders.choose_spec.choose_spec
  obtain ⟨δ,B,hBall,bound,hBound,hFixed,hPeriod⟩ := hChoice.2 J band hJ
  have hPhysicalMass : Summable readPhysical :=
    (summable_testedPlaneHistory D g anchor J hJ j Y hChoice.1).of_norm
  refine ⟨⟨δ,B,hBall,bound,hBound,hFixed⟩,?_⟩
  exact tendsto_testedOrder_of_regroupedAllocations periodOrder readPhysical tested
    hPhysicalMass hTestedMass (fun n hn key _ => hRegroup n hn key) hPeriod

/-- The grouped orders use the same chosen plane words as the per-word
spatial mass, so the comparison can use their placement integrability.
Each allocation also receives the summability of its physical history read. -/
theorem routeB_selectedUVFirstOrders_of_regroupedScalarAllocations_withPlaneWordMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hPhysical : RouteBPhysicalLogOrdersWithPlaneWordMassOn P d Z)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (hg : |g| < d)
    (j m : ℕ) (T : State) (c : Fin 3 → Fin 2 → ℂ)
    (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+) (band : ℝ) :
    let D := packet7C3SelectedChart P i
    let J := fun l ω => packet9TransportedSourceR (packet9ChiralityTransport D c) (a l) k ω
    let U := routeBReceiverAlternated (prepared D g j (T j))
    let hOrders := hPhysical i g hg j (m+1) (Nat.succ_pos m)
    let V := hOrders.choose
    let Y := hOrders.choose_spec.choose
    let anchor : Fin (m+1) := ⟨m, Nat.lt_succ_self m⟩
    let periodOrder := routeBMarkedTestedPeriodOrder D anchor J j (Z i g j) V
    let readPhysical := routeBMarkedTestedPlaneHistory D g anchor J j Y
    let tested := routeBTestedPlaneOccurrence D g j U a k
    let F := packet9BareProfileFourier J (packet9InitialDensity D g)
    let logOrder (L : ℝ) (hL : 0 < L) (N n : ℕ) :=
      gmt20MixedDerivative (routeBWindowShellLogOrder ⟨D,L,hL,N⟩ g F j n)
    let PhysicalOrder (n : ℕ) := {o : Packet9MarkedOccurrence (m+1) // o.2.2.1.r + 1 = n}
    let TestedOrder (n : ℕ) := {o : (Fin (m+1) → Fin 3) ×
      SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg) // o.2.r + 1 = n}
    (hJ : Packet9FourierSupportedIn band J) →
    (hTestedMass : Summable (fun o => ‖tested o‖)) →
    (hRegroup : ∀ n, 0 < n →
      ∀ key : Σ r : ℕ, (Fin (r+1) → ℕ) × (Fin (m+1) → Fin (r+1)),
        Summable (fun o : {o : PhysicalOrder n // routeBMarkedScalarAllocation o.val.2.2.1 = key} =>
          readPhysical o.val.val) →
        (∑' o : {o : PhysicalOrder n // routeBMarkedScalarAllocation o.val.2.2.1 = key},
          readPhysical o.val.val) =
        ∑' o : {o : TestedOrder n // routeBMarkedScalarAllocation o.val.2 = key},
          tested o.val.val) →
    (∃ δ B : ℝ, Packet9SignedShellUniformRatioBall D g J j δ B ∧
      ∃ bound : ℕ → ℝ, Summable bound ∧
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
          (∀ᶠ N in atTop,
            HasSum (logOrder L hL N) (gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) ∧
            ∀ n, ‖logOrder L hL N n‖ ≤ bound n) ∧
          (∀ n, Tendsto (fun N => logOrder L hL N n) atTop (𝓝 (periodOrder L n))) ∧
          Tendsto (fun N => gmt20MixedDerivative (shell ⟨D,L,hL,N⟩ g F j)) atTop
            (𝓝 (gmt20MixedDerivative (packet9MarkedCutoffFreeShell D g (Z i g) J j L)))) ∧
    ∀ n, Tendsto (fun L : ℝ => periodOrder L n) atTop
      (𝓝 (∑' o : TestedOrder n, tested o.val)) := by
  intro D J U hOrders V Y anchor periodOrder readPhysical tested F logOrder
    PhysicalOrder TestedOrder hJ hTestedMass hRegroup
  have hChoice := hOrders.choose_spec.choose_spec
  obtain ⟨δ,B,hBall,bound,hBound,hFixed,hPeriod⟩ := hChoice.2.2 J band hJ
  have hPhysicalMass : Summable readPhysical :=
    (summable_testedPlaneHistory D g anchor J hJ j Y hChoice.1).of_norm
  refine ⟨⟨δ,B,hBall,bound,hBound,hFixed⟩,?_⟩
  exact tendsto_testedOrder_of_regroupedAllocations periodOrder readPhysical tested
    hPhysicalMass hTestedMass hRegroup hPeriod

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
