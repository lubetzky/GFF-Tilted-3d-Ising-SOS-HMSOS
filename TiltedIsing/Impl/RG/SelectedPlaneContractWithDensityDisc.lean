-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunOccurrenceSums
public import TiltedIsing.Impl.RG.SelectedPlaneSeedAndStep
public import TiltedIsing.Impl.Reference.PlaneHistoryIntegrable
public import TiltedIsing.Impl.Reference.PositionKineticAtoms
public import TiltedIsing.Impl.Reference.C3WardRestoredReadout
public import TiltedIsing.Impl.Reference.C3NativeOccurrenceTransport
public import TiltedIsing.Impl.Reference.C3QuarticSampledSeed
public import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic

@[expose] public section

open Classical Filter MeasureTheory Topology
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Transfer
open scoped SchwartzMap BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
noncomputable section
namespace PlaneContract

abbrev Plane := ReferenceSamplingPlane
abbrev State := ℕ → SelectedPlaneWords
abbrev Profiles (m : ℕ) := Fin m → Fin 3 → 𝓢(Plane, ℂ)
abbrev Colour := Fin 2 → Fin 3

def coupled {m : ℕ} (c : Fin 3 → Bool → ℂ) (a : Profiles m) :=
  fun h ω => ∑ t, c t ω • a h t

def prepared (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (v : SelectedPlaneWords) : SelectedPlaneWords := fun f m β col =>
  ((1 + nativeStepRatio D g j)⁻¹ ^ (f / 2) : ℂ) • v f m β col -
    (match f, m, β with
     | 2, 0, b => VectorMeasure.dirac 0 (∑ a : Fin 2,
         if (fun k => (b k).1) = nativePositionLocalPairColors (b 0).1.1 ∧
             selectedPlaneDirections (b 0) = [] ∧ selectedPlaneDirections (b 1) = [a]
         then nativePositionKineticContacts D g j 0
           (nativePositionKineticLabel (b 0).1.1 a)
         else 0)
     | _, _, _ => 0)

def seedOrder (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (top : NativeUVC3TopDilation) {f m : ℕ} (β : Fin f → SelectedPlaneLeg)
    (col : Fin m → Fin 3) (o : Slots f m) (r : ℕ) (E : Set (Pos f m))
    (L : ℝ) (hL : 0 < L) (M : ℕ) : ℂ :=
  let s := packet7InitialRadius D / 2
  let hs := packet7C3PositionScale_pos D
  let hT := mul_pos hs hL
  letI : Fact (0 < s*L) := ⟨hT⟩
  let P := packet7C3Parameters D
  if ∀ l, (β l).2 = JetMultiIndex.zero then
    (m.factorial : ℂ) * ((g : ℂ) / P.discriminant)^r *
      ∑ χ : Fin m → Bool,
        (∏ l, c (col l) (χ l) /
          ((s : ℂ) * P.sqrtDisc * packet9InitialDensity D g (if χ l then 1 else -1))) *
        nativeUVC3TopCoefficient (s*L) s hT hs top 0 M r χ (fun l => (β l).1) o E
  else 0

def RestoredSeed (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ)
    (v : SelectedPlaneWords) : Prop :=
  ∃ k : ℤ, ∃ top : NativeUVC3TopDilation,
    (∀ L : ℝ, 0 < L → ∀ M : ℕ, ∀ l, (packet7C3Parameters D).uvCutoff L ((M : ℤ)+k+1) l =
      nativeUVC3TopCutoff ((packet7InitialRadius D / 2)*L) top M l) ∧
    ∀ f m : ℕ, Even f → ∀ hf : 0 < f, m ≤ 2 → ∀ β col,
      let o : Slots f m := .inl ⟨0,hf⟩
      ∃ A : ℕ → VM f m,
        (∑' r, (A r).variation Set.univ) < ⊤ ∧
        ∀ E, MeasurableSet E →
          (∀ r, ViaUV D 0 (seedOrder D g c top β col o r E) (A r E)) ∧
          HasSum (fun r => A r E) (v f m β col E)

def finiteSeedRead (D : AdaptedInfraredCutoffData) (g ρ : ℝ)
    (c : Fin 3 → Bool → ℂ) : Prop :=
  ∀ m, m ≤ 2 → ∀ a : Profiles m,
    let J := coupled c a
    Packet9FourierSupportedIn ρ J →
    ∀ L : ℝ, 8 ≤ packet9TorusSize D L 0 → ∀ᶠ N : ℤ in atTop,
      ∀ u : Finset (Fin (4*irDim (packet7InitialRadius D) L)), u.Nonempty →
        let F := packet9BareProfileFourier J (fun _ => 1)
        let coeff := fun t => (basis _).repr (logNormalized (gmt20SignedUVWeight
          (packet7C3Parameters D) packet7C3UVProfile (packet7InitialRadius D)
          packet7Gaussian g (packet9BareProfileFourier J (packet9InitialDensity D g)) L N t)) u
        AnalyticAt ℂ coeff 0 ∧
        HasSum (fun r : ℕ => ∑ ω : Fin m → ℤˣ, packet7C3WardUVOrder D g L N r ω
          (fun i => packet7C3WardPeriodizedFourier D L (F i (ω i))) u)
          (gmt20MixedDerivative coeff)

def vacuumRatio (D : AdaptedInfraredCutoffData) (g L₀ : ℝ) : Prop :=
  (‖nativeStepRatio D g 0‖ ≤ 1/4 ∧ ∀ L ≥ L₀, ∀ᶠ N : ℤ in atTop,
    scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0) ∧
  (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/2) ∧ ∀ ω, packet9InitialDensity D g ω ≠ 0

def incomingMass (D : AdaptedInfraredCutoffData) (g κ : ℝ) (V : State) : Prop :=
  ∀ j f m, Even f → 0 < f → m ≤ 2 → ∀ β col,
    let U := prepared D g j (V j) f m β col
    IsFiniteMeasure U.variation ∧
    (∫⁻ y, referencePlanar_steinerWeight κ (((2:ℝ)^j)⁻¹ • y) ∂U.variation) < ⊤

def sector (n m : ℕ) : Prop := Even n ∧ m ≤ 2 ∧ (0 < n ∨ m = 2)

def anchor {n m : ℕ} (h : sector n m) : Slots n m :=
  if hn : 0 < n then .inl ⟨0,hn⟩
  else .inr ⟨1, by rcases h.2.2 with h | h <;> omega⟩

abbrev histories {n m : ℕ} {out : Fin n → SelectedPlaneLeg}
    (d : SelectedPlaneShape (m := m) out) :=
  JetKernelOneStepWickHistories (selectedPlaneOccurrenceFamily d).blackVertex
    (selectedPlaneOccurrenceFamily d).whiteVertex

def historyOK (D : AdaptedInfraredCutoffData) (g : ℝ) (V : State) : Prop :=
  ∀ j n m (h : sector n m) (out : Fin n → SelectedPlaneLeg) (col : Fin m → Fin 3)
    (d : SelectedPlaneShape (m := m) out) (H : histories d),
    let A := selectedPlaneOccurrenceFamily d
    let U := selectedPlaneVertexInput d (prepared D g j (V j)) col
    let dirs := fun i l => selectedPlaneDirections (d.legs i l)
    Integrable (fun p : PlacedBlocks d.fields d.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
      selectedPlaneOccurrenceFactor d * planeHistoryDensityAt D g j A d.pick
        (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d) dirs H.1.val H.2.val
        (nativePositionHistoryPlacement A d.pick H 0 p.1 p.2))
      ((referenceUV_coefficientProduct U).variation.prod
        (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))) ∧
    IsFiniteMeasure (nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j)
      A d.pick H 0 (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d) dirs
      d.sourceSlots (anchor h) U (selectedPlaneOccurrenceFactor d)).variation

def absoluteRows (D : AdaptedInfraredCutoffData) (g κ : ℝ) (V : State) : Prop :=
  ∀ j n m (h : sector n m) (out : Fin n → SelectedPlaneLeg) (col : Fin m → Fin 3),
    (∑' d : SelectedPlaneShape (m := m) out, ∑ H : histories d,
      let U := selectedPlaneVertexInput d (prepared D g j (V j)) col
      let μ := nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j)
        (selectedPlaneOccurrenceFamily d) d.pick H 0 (selectedPlaneBlackColour d)
        (selectedPlaneWhiteColour d) (fun i l => selectedPlaneDirections (d.legs i l))
        d.sourceSlots (anchor h) U (selectedPlaneOccurrenceFactor d)
      ∫⁻ y, referencePlanar_steinerWeight κ (((2:ℝ)^j)⁻¹ • y) ∂μ.variation) < ⊤

-- The second conjunct has the shape-and-history index and colour binder.
def setwiseStep (D : AdaptedInfraredCutoffData) (g : ℝ) (V : State) : Prop :=
  (∀ j n m (hn : 0 < n) (_ : Even n) (_ : m ≤ 2) (out : Fin n → SelectedPlaneLeg)
    (col : Fin m → Fin 3) E, MeasurableSet E →
    HasSum (fun d : SelectedPlaneShape (m := m) out =>
      selectedPlaneOccurrenceRow d D g j (prepared D g j (V j)) col (.inl ⟨0,hn⟩) E)
      (V (j+1) n m out col E)) ∧
  ∀ j E, MeasurableSet E → ∀ col : Colour,
    HasSum (fun o : SelectedP180ShapeHistory =>
      selectedP180PlaneOccurrenceTerm D g j (prepared D g j (V j)) col (.inr 1) o E)
      (V j 0 2 Fin.elim0 col E)

theorem planeSetwise_of_step {D g V} (step : setwiseStep D g V) (j : ℕ)
    (S : Set (Pos 0 2)) (hS : MeasurableSet S) :
    HasSum (fun o : SelectedP180ScalarOccurrence =>
      selectedP180PlaneOccurrenceTerm D g j (prepared D g j (V j)) o.1 (.inr 1) o.2 S)
      (∑ col : Colour, V j 0 2 Fin.elim0 col S) :=
  selectedP180PlaneOccurrenceSetwiseSum_of_perColourRows D g j (prepared D g j (V j))
    (.inr 1) (fun col E => V j 0 2 Fin.elim0 col E) S (step.2 j S hS)

abbrev SymbolPos (n m : ℕ) := Slots n m → Plane
abbrev SymbolWords (n m : ℕ) := (Fin n → JetLeg) → (Fin m → Fin 3) →
  VectorMeasure (SymbolPos n m) ℂ

-- Bounded measurable sets determine the locally finite kernel, including atoms.
def orderedRestore {n m : ℕ} (b : SymbolWords n m) (K : Packet9PlaneKernelR n m) : Prop :=
  ∀ α col (E : Set (SymbolPos n m)), MeasurableSet E → Bornology.IsBounded E →
    let test (π : Equiv.Perm (Fin n)) (x : SymbolPos n m) (z : Plane) :=
      E.indicator (fun _ => (1:ℂ)) (fun h => z + x (Sum.map π.symm id h))
    IntegrableOn (K α col).density E (K α col).base ∧
    (∀ π : Equiv.Perm (Fin n),
      Integrable (fun p : SymbolPos n m × Plane => test π p.1 p.2)
        ((b (α ∘ π) col).variation.prod volume)) ∧
    (∫ x in E, (K α col).density x ∂(K α col).base) =
      (m.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin n), (π.sign : ℂ) *
        ∫ᵛ x, (∫ z : Plane, test π x z) ∂[ContinuousLinearMap.mul ℝ ℂ; b (α ∘ π) col]

def selectedPlaneNormalization : Prop :=
  ∀ n m, Nonempty (Slots n m) → ∀ b : SymbolWords n m,
    (∀ α col, IsFiniteMeasure (b α col).variation) →
      ∃ K : Packet9PlaneKernelR n m, orderedRestore b K

def physical (D : AdaptedInfraredCutoffData) : (ℝ × ℝ) ≃L[ℝ] Plane :=
  (nativeUVC3PositionEquiv (packet7C3Parameters D) (packet7InitialRadius D/2)
    (packet7C3PositionScale_pos D)).symm.trans
      (((LinearEquiv.finTwoArrow ℝ ℝ).symm.trans
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm).toContinuousLinearEquiv)

-- Coefficient of a symbol-coordinate derivative in the transformed square derivative.
def jetTransport (D : AdaptedInfraredCutoffData) (src dst : JetMultiIndex) : ℂ :=
  let unit : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
  let p : MvPolynomial (Fin 2) ℂ :=
    ∏ i : Fin 2, (∑ k : Fin 2, MvPolynomial.C (((physical D (unit i)) k : ℝ) : ℂ) *
      MvPolynomial.X k) ^ src.val i
  p.coeff (Finsupp.equivFunOnFinite.symm dst.val)

def symbolWords (D : AdaptedInfraredCutoffData) (v : SelectedPlaneWords)
    (n m : ℕ) : SymbolWords n m := fun α col =>
  let labels := packet7C3SeedLabelEquiv D n (fun i => referenceTorus_jetToLabel (α i).1)
  ∑ γ : Fin n → JetMultiIndex,
    ((packet7C3SeedPhysicalFactor D n : ℂ) * ∏ i, jetTransport D (γ i) (α i).2) •
      (v n m (fun i => (labels i, γ i)) col).map (fun x h => physical D (x h))

def normalizedOutputs (D : AdaptedInfraredCutoffData) (V : State) : Prop :=
  ∀ j n m, sector n m → ∃ K : Packet9PlaneKernelR n m,
    orderedRestore (symbolWords D (V j) n m) K

theorem normalizedOutputs_of_finite {D V} (h : selectedPlaneNormalization)
    (hf : ∀ j n m, sector n m → ∀ α col,
      IsFiniteMeasure ((symbolWords D (V j) n m α col).variation)) : normalizedOutputs D V :=
  fun j n m hs => h n m ⟨anchor hs⟩ _ (hf j n m hs)

def displacement (D : AdaptedInfraredCutoffData) (x : Pos 0 2) : Plane :=
  physical D (x (.inr 0) - x (.inr 1))

def pairSet (D : AdaptedInfraredCutoffData) (μ : VM 0 2) (E : Set Plane) : ℂ :=
  (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 / 2) * μ (displacement D ⁻¹' E)

def scalarRow (D : AdaptedInfraredCutoffData) (g : ℝ) (V : State) (j : ℕ)
    (o : SelectedP180ShapeHistory) (col : Colour) : VM 0 2 :=
  selectedP180PlaneOccurrenceTerm D g j (prepared D g j (V j)) col (.inr 1) o

def colourSum (D : AdaptedInfraredCutoffData) (g : ℝ) (V : State) : Prop :=
  ∀ j (E : Set Plane), MeasurableSet E → ∀ col : Colour,
    HasSum (fun o : SelectedP180ShapeHistory => pairSet D (scalarRow D g V j o col) E)
      (pairSet D (V j 0 2 Fin.elim0 col) E)

theorem colourSum_of_setwiseStep {D g V} (hs : setwiseStep D g V) : colourSum D g V := by
  intro j E hE col
  have hm : Measurable (displacement D) :=
    (physical D).continuous.measurable.comp ((measurable_pi_apply _).sub (measurable_pi_apply _))
  exact (hs.2 j _ (hm hE) col).mul_left (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 / 2)

-- a is already in native coordinates. The outer integral restores the free translation.
def shellIdentification (D : AdaptedInfraredCutoffData) (g ρ : ℝ)
    (c : Fin 3 → Bool → ℂ) (V : State) : Prop :=
  ∀ a : Profiles 2, (∀ h, Packet9SourceBandTest ρ (a h)) →
    let J := coupled c a
    Packet9ScalarUVGerm D g J ∧ Packet9FiniteWindowViaUVAt D g J ∧
    Packet9UVAnalytic D g J ∧ Packet9UVDerivFirstLimit D g J ∧ Packet9PlaneUVLimit D g J ∧
    (∀ H j, j < H → ∀ L : ℝ, ∀ hL : 0 < L, 8 ≤ packet9TorusSize D L H →
      ∀ᶠ M : ℕ in atTop,
        let w : Window := ⟨D,L,hL,M⟩
        let F := packet9BareProfileFourier J (packet9InitialDensity D g)
        LocalValuesConverge (packet7InitialRadius D) (ordinary w g j) ∧
        (∀ l ≤ j+1, scalarPart (W w g F l 0) ≠ 0) ∧
        (∀ l ≤ j, 1 + zAt w g l ≠ 0) ∧ AnalyticAt ℂ (shell w g F j) 0) ∧
    ∀ j, let μ := V j 0 2 Fin.elim0
      let test := fun (col : Colour) (x : Pos 0 2) (z : Plane) =>
        a 0 (col 0) (z + displacement D x) * a 1 (col 1) z
      (∀ col, IsFiniteMeasure (μ col).variation ∧
        Integrable (fun p : Pos 0 2 × Plane => test col p.1 p.2) ((μ col).variation.prod volume)) ∧
      packet9PlaneShell D g J j = ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
        ∑ col : Colour, ∫ᵛ x, (∫ z : Plane, test col x z) ∂[ContinuousLinearMap.mul ℝ ℂ; μ col]

def atMember (D : AdaptedInfraredCutoffData) (g ρ κ L₀ : ℝ)
    (c : Fin 3 → Bool → ℂ) : Prop :=
  ∃ V : State, RestoredSeed D g c (V 0) ∧ finiteSeedRead D g ρ c ∧ vacuumRatio D g L₀ ∧
    incomingMass D g κ V ∧ historyOK D g V ∧ absoluteRows D g κ V ∧
    setwiseStep D g V ∧ shellIdentification D g ρ c V ∧ normalizedOutputs D V ∧ colourSum D g V

theorem atMember_of_rows {D g ρ κ L₀ c} (V : State)
    (hs : RestoredSeed D g c (V 0)) (hf : finiteSeedRead D g ρ c) (hz : vacuumRatio D g L₀)
    (hm : incomingMass D g κ V) (hi : historyOK D g V) (ha : absoluteRows D g κ V)
    (hr : setwiseStep D g V) (hl : shellIdentification D g ρ c V) (hn : normalizedOutputs D V) :
    atMember D g ρ κ L₀ c :=
  ⟨V, hs, hf, hz, hm, hi, ha, hr, hl, hn, colourSum_of_setwiseStep hr⟩

def onSelected {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b)
    (Q : AdaptedInfraredCutoffData → ℝ → ℝ → ℝ → ℝ → (Fin 3 → Bool → ℂ) → Prop) : Prop :=
  ∃ ε κ L₀ : ℝ, 0 < ε ∧ 0 < κ ∧ ∀ i : W.weights × DressedSourceParameter s.val b,
    let D := packet7C3SelectedChart P i
    ∀ {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x,y) ∈ F.K}
      {w : LiquidHoneycombWeights} {d C : ℝ} {ν : StationaryErgodicLozengeLaw}
      (T : Packet8NativeTrajectoryAt hb hx w d), T.native = D →
      ∃ ρ : ℝ, Packet9BandRadius T.native ρ ∧
      ∀ (M : Packet8NativeSelectedMemberAt ν T) (inv : ℝ → ℝ) (δ : ℝ) (hδ : 0 < δ)
        (hZ : ∀ u : ℝ, |u| < δ → ∀ j, 0 < (packet7C3Field T.native u j).re)
        (Md : Packet8NativeSelectedDensityAt M (packet7C3ReferenceDensityHistory
          T.native inv δ hδ hZ) C),
        let g := inv T.quarticLimit
        |g| < ε → (hSmallDisc : |g| < δ) →
          Q T.native g ρ κ L₀ (packet9ChiralityTransport T.native Md.c)

def selectedPlaneSeedAndStep {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) : Prop :=
  onSelected P atMember

theorem selectedPlaneSeedAndStep_of_rows {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b)
    (h : onSelected P (fun D g ρ κ L₀ c =>
      ∃ V : State, RestoredSeed D g c (V 0) ∧ finiteSeedRead D g ρ c ∧ vacuumRatio D g L₀ ∧
        incomingMass D g κ V ∧ historyOK D g V ∧ absoluteRows D g κ V ∧
        setwiseStep D g V ∧ shellIdentification D g ρ c V ∧ normalizedOutputs D V)) :
    selectedPlaneSeedAndStep P := by
  obtain ⟨ε, κ, L₀, he, hk, hi⟩ := h
  refine ⟨ε, κ, L₀, he, hk, fun i => ?_⟩
  intro D F β x y hb hx w d C ν T ht
  obtain ⟨ρ, hρ, hr⟩ := hi i (C := C) (ν := ν) T ht
  refine ⟨ρ, hρ, ?_⟩
  intro M inv δ hδ hZ Md g hg hSmallDisc
  obtain ⟨V, hs, hf, hz, hm, hi', ha, hstep, hlim, hn⟩ :=
    hr M inv δ hδ hZ Md hg hSmallDisc
  exact atMember_of_rows V hs hf hz hm hi' ha hstep hlim hn

-- supplies the independently identified pure subseries on the same occurrences.
theorem markedSetwise_of_pure {D g V} (h : colourSum D g V) (j : ℕ)
    (pureRow : SelectedP180ShapeHistory → Colour → Set Plane → ℂ)
    (pure : Colour → Set Plane → ℂ) (E : Set Plane) (hE : MeasurableSet E)
    (hp : ∀ col, HasSum (fun o => pureRow o col E) (pure col E)) :
    ∀ col, HasSum (fun o => pairSet D (scalarRow D g V j o col) E - pureRow o col E)
      (pairSet D (V j 0 2 Fin.elim0 col) E - pure col E) :=
  fun col => (h j E hE col).sub (hp col)

end PlaneContract
export PlaneContract (selectedPlaneSeedAndStep selectedPlaneSeedAndStep_of_rows)
end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
