-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceBBFFibreFourier
public import TiltedIsing.Impl.RG.RouteBReferencePlaneAllocationFourier
public import TiltedIsing.Impl.RG.RouteBReferenceRootedMatchingPlaneReadout
public import TiltedIsing.Impl.RG.RouteBReferenceProfileIncomingBand
import TiltedIsing.Impl.RG.RouteBReferenceIncomingConstantMomentum
import TiltedIsing.Impl.RG.RouteBReferenceIncomingChildMass
import all TiltedIsing.Impl.RG.RouteBReferenceShapeFibre

/-! # Comparison of the signed tested fibres at a complete allocation -/

public section

open MeasureTheory
open scoped BigOperators FourierTransform SchwartzMap
open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Classical Packet3 PlaneContract

/-- Incoming Fourier readouts for a fixed prepared shell. Each
readout concerns the actual ordered lattice child and the signed sum
of plane receiver leaves on the reciprocal branch. -/
@[expose] def Packet9RouteBPreparedIncomingOnBand
    (D : AdaptedInfraredCutoffData) (j : ℕ) (band : ℝ) (M : ℕ)
    (U : SourceWord → Raw) (words : SelectedPlaneWords) : Prop :=
  ∀ f m (hf : 2 ≤ f), Even f → m ≤ M → ∀ (α : Fin f → Fin 4)
  (p : Fin f → ℝ × ℝ) (ζ : Fin m → ReferenceSamplingPlane) (c₀ : Fin m → Fin 3),
  (∑ l, referenceFlavorCharge (α l)) = 0 →
  (∀ l, momentumNorm (D.A (p l)) < 2 * infraredScale D.shell j) →
  (∀ l, ‖referenceWickAngularMomentum (ζ l)‖ ≤ band) →
  let ξ (l : Fin m) := referenceWickAngularMomentum (ζ l)
  let charge := (∑ l, infraredPhysicalMomenta D.shell.p α p l) + ∑ l, ξ l
  InfraredReciprocalMomentum charge →
  let e := nativeUVC3LatticeSlots f m hf
  HasSum (fun y : (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+m-1) =>
    let x : Fin f ⊕ Fin m → Pt := y.2.val ∘ e.symm
    let u (l : Fin m) : CoefficientRgEdge := (selectedPatchFourierCoord (x (.inr l)), c₀ l)
    U (List.ofFn u) f (fun l => (α l, y.1 l)) (x ∘ Sum.inl) *
      (jetSymbolPhase α p (x ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
      ∏ l, o4WardSamplingPhase (ξ l) (rgIntegerDisplacement (x (.inr l))))
    (if charge = 0 then ((f.factorial : ℂ) / (m.factorial : ℂ)) *
      (packet7C3SeedPhysicalFactor D f : ℂ) *
        ∑ δ : Fin f → JetMultiIndex,
          let β l := routeBVacuumJetLegEquiv D (α l, δ l)
          receiverLeaf D (words f m β c₀) (selectedPlaneDirections ∘ β)
            (Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • p l)) ζ)
      else 0)

private theorem childMass_of_preparedIncomingOnBand
    (D : AdaptedInfraredCutoffData) (j : ℕ) (band : ℝ) (M : ℕ) (hb : 0 ≤ band)
    {r N n : ℕ} (A : GaussianOccurrenceFamily (Fin r) N) (owner : Fin (n+1) → Fin r)
    (pivot : (i : Fin r) → Fin (A.words i).length) (v : Fin r)
    (hf : 2 ≤ (A.words v).length) (hPivot : pivot v = ⟨0, by omega⟩)
    (he : Even (A.words v).length) (hOrder : (item5AllocationSlots owner v).length ≤ M)
    (U : SourceWord → Raw) (words : SelectedPlaneWords)
    (hRaw : ∀ w f (a : Fin f → JetLeg) x, (∑ l, referenceFlavorCharge (a l).1) ≠ 0 → U w f a x = 0)
    (hIncoming : Packet9RouteBPreparedIncomingOnBand D j band M U words) :
    Summable (fun y : Item5ChildAllocation (L := JetLeg) A pivot owner v =>
      ‖U ((item5AllocationSlots owner v).map y.2) (A.words v).length
        (fun l => (y.1.val l).1) (fun l => (y.1.val l).2)‖) := by
  apply incomingChildMass_of_hasSum D j A owner pivot v hf hPivot U hRaw
  intro α col p hp hn
  have hZero : ∑ l, infraredPhysicalMomenta D.shell.p α (fun _ => p) l = 0 :=
    infraredPhysicalMomenta_sum_constant_of_neutral _ α p hn
  have hRef : referenceWickAngularMomentum 0 = 0 := by simp [referenceWickAngularMomentum]
  have hRead := hIncoming _ _ hf he hOrder α (fun _ => p) (fun _ => 0) col hn (fun _ => hp)
    (fun _ => by simpa only [hRef, norm_zero] using hb)
    ⟨0, 0, by simp [hZero, hRef] <;> rfl⟩
  simp only [hRef] at hRead
  exact ⟨_, hRead⟩

variable (D₀ : AdaptedInfraredCutoffData) (band g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
  (V : RouteBReferenceOrders)
  (hfin : ∀ f n hf χ α, (∑' r, (((g : ℂ) /
    (packet7C3Parameters (physicalNativeShellChart D₀)).discriminant)^r •
    V f n hf χ α r).variation Set.univ) ≠ ⊤)
  (hV : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
    (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
    ∀ n, V f m hf χ α n = 0)
  (hRatio : ∀ k, 1 + routeBReferenceIncoming (physicalNativeShellChart D₀) g k ≠ 0)
  (j : ℕ) (hz : ‖nativeStepRatio (physicalNativeShellChart D₀) g j‖ ≤ 1 / 2)
  {r n : ℕ} (d : SourceRGVacuumColorDatum (r+1)) (owner : Fin (n+1) → Fin (r+1))
  {ε R : ℝ} {S : ℕ × ℕ → ℝ} {a : Fin (n+1) → EdgeSourceProfiles}
  (ha : Packet10UniformAnnularEdgeProfiles ε R S a) (k : ℕ+)
  (hBand : R / ((k : ℕ) : ℝ) ≤ band)
  (hSmall : ((n+1 : ℕ) : ℝ) * (R / ((k : ℕ) : ℝ)) < 2 * Real.pi)
  (words : SelectedPlaneWords)

local notation "D" => physicalNativeShellChart D₀
local notation "G" => sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j)

include hV hRatio hz ha hBand hSmall

/-- The tested plane and lattice fibres agree on one complete source
allocation when the incoming signed Fourier readouts and the absolute
row masses are available on that shell. -/
theorem packet9RouteB_signedAllocation_eq_of_incoming
    (hLine : ∀ x y : JetLeg, Summable (fun t : Pt => ‖(G).value (x,t) (y,0)‖))
    (hNeutral : ∀ f m, 2 ≤ f → Even f → m ≤ n+1 → ∀ β col,
      ¬ PlaneFlavourNeutral D (Prod.fst ∘ β) → words f m β col = 0)
    (hFin : ∀ f m, 2 ≤ f → Even f → m ≤ n+1 → ∀ β col,
      IsFiniteMeasure (words f m β col).variation) :
    let Z := packet9RouteBReferenceAllOrderTaylorRun D₀ band g c V hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic D₀ g { Z with source := -Z.source }).toPrimitive
    let U := Q.sourcePrepared j
    let I := Σ e : Fin (n+1) → CoefficientRgEdge, BulkVacuumRowIndex (List.ofFn e).length
    let root (u : I) : Σ t : ℕ, SourceRGVacuumColorDatum (t+1) × (Fin (n+1) → Fin (t+1)) :=
      ⟨u.2.1,u.2.2.1,u.2.2.2.1 ∘ Fin.cast List.length_ofFn.symm⟩
    let tested (u : I) :=
      (((n+1).factorial : ℂ) * 1 * (-1 : ℂ)^(n+1) * ∏ l, packet9LatticeProfiles a k l (u.1 l)) *
        bulkVacuumBBFRow (Q.paired j) U (List.ofFn u.1) u.2
    let Shape := SelectedPlaneShape (m := n+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)
    let L := {legs : ∀ i, Fin (d.degree i+2) → SelectedPlaneLeg // ∀ i l, (legs i l).1.2 = d.color i l}
    let J (col : Fin (n+1) → Fin 3) (l : Fin (n+1)) :=
      packet9TransportedSourceR (fun r _ => if r = col l then 1 else 0) (a l) k true
    let ν (col : Fin (n+1) → Fin 3) (s : Shape) := selectedPlaneOccurrenceRow s D g j words col (.inr 0)
    ((∀ s col, IsFiniteMeasure (ν col s).variation) ∧
      (∀ (s : Shape) col, ∀ H : histories s,
        Integrable (fun y : PlacedBlocks s.fields s.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
          selectedPlaneOccurrenceFactor s * planeHistoryDensityAt D g j (selectedPlaneOccurrenceFamily s)
            s.pick (selectedPlaneBlackColour s) (selectedPlaneWhiteColour s)
            (fun i l => selectedPlaneDirections (s.legs i l)) H.1.val H.2.val
            (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily s) s.pick H 0 y.1 y.2))
          ((referenceUV_coefficientProduct (selectedPlaneVertexInput s words col)).variation.prod
            (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))) →
    (∀ e : Fin (n+1) → CoefficientRgEdge,
      Summable (fun u => ‖bulkVacuumBBFRow (Q.paired j) U (List.ofFn e) u‖)) →
    Summable (fun u => ‖tested u‖) →
    Packet9RouteBPreparedIncomingOnBand D j band (n+1) U words →
      (∑' x : (Fin (n+1) → Fin 3) × L, (-1 : ℂ)^(n+1) * ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
        ∫ᵛ y, (∫ z, ∏ l, J x.1 l (z + physical D (y (.inr l))))
          ∂[ContinuousLinearMap.mul ℝ ℂ; ν x.1 (packet9RouteBVacuumShapeFibreEquiv d owner x.2).val]) =
        ∑' u : {u // root u = ⟨r,d,owner⟩}, tested u.val := by
  classical
  intro Z Q U I root tested Shape L J ν hRows hWord hTest hIncoming
  let zero : L := ⟨fun i l => ((false, d.color i l), JetMultiIndex.zero), fun _ _ => rfl⟩
  let s := packet9RouteBScalarShapeOfWords d.even (fun i => by omega) zero.val owner
    (packet9RouteBVacuumLegs_balanced d zero.val zero.property)
  have hd : packet9RouteBVacuumDatum s = d :=
    packet9RouteBVacuumDatum_of_words d owner zero.val zero.property
  obtain ⟨b,w,hLattice⟩ := packet9RouteB_testedBBFFibre_eq_rootedFourier_of_childMass
    D₀ band g c V hfin hV hRatio j d owner ha k hSmall hLine hWord hTest
  let A := relabelledFamily (selectedPlaneOccurrenceFamily s) b w (Equiv.refl (Fin 0))
  let pick := relabelPick s.pick b w (Equiv.refl (Fin 0))
  have hFields (v : Fin (r+1)) : 2 ≤ (A.words v).length := by
    obtain ⟨he, _⟩ := vacuumMatchedChildFieldCoordinates D s b w (Equiv.refl _) (fun _ => 0)
      (fun _ => JetMultiIndex.zero) (fun _ => 0) (fun _ => 0) v
    rw [← he]
    obtain ⟨f,hf⟩ := s.fields_even v
    have hp := s.fields_positive v
    omega
  let pivot (v : Fin (r+1)) : Fin (A.words v).length := ⟨0, by have := hFields v; omega⟩
  have hRaw (e : SourceWord) (f : ℕ) (a : Fin f → JetLeg) (x : Fin f → Pt)
      (hn : (∑ l, referenceFlavorCharge (a l).1) ≠ 0) : U e f a x = 0 := by
    dsimp only [U,Q]
    rw [packet9RouteBReferenceAllOrderRun_negatedContacts D₀ band g c V hfin]
    exact packet9RouteBReferenceAllOrderRun_prepared_neutral D₀ band g (-c) V hfin hV hRatio j e f a x hn
  have hOrder (v : Fin (r+1)) : (item5AllocationSlots owner v).length ≤ n+1 := by
    let E := item5AllocationSlotsEquiv owner v
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (Subtype.val ∘ E) (Subtype.val_injective.comp E.injective)
  have hSources (v : Fin (r+1)) : s.sources v ≤ n+1 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
      (fun l : Fin (s.sources v) => s.sourceSlots.symm ⟨v,l⟩)
      (fun _ _ h => (Sigma.mk.inj_iff.mp (s.sourceSlots.symm.injective h)).2.eq)
  have hFieldEven (v : Fin (r+1)) : Even (A.words v).length := by
    obtain ⟨he, _⟩ := vacuumMatchedChildFieldCoordinates D s b w (Equiv.refl _) (fun _ => 0)
      (fun _ => JetMultiIndex.zero) (fun _ => 0) (fun _ => 0) v
    exact he ▸ s.fields_even v
  have hb : 0 ≤ band := (div_nonneg (ha.1.le.trans ha.2.1.le) (by positivity)).trans hBand
  have hChild (v : Fin (r+1)) :=
    childMass_of_preparedIncomingOnBand D j band (n+1) hb A owner pivot v
      (hFields v) rfl (hFieldEven v) (hOrder v) U words hRaw hIncoming
  have hLF := hLattice pivot hChild
  let shape (l : L) := vacuumShapeWithLegs s l.val l.property
  have hsFields (v : Fin (r+1)) : 2 ≤ s.fields v := by
    have hp := s.fields_positive v
    obtain ⟨q,hq⟩ := s.fields_even v
    omega
  have hFinAt (col : Fin (n+1) → Fin 3) (l : L) (v : Fin (r+1)) :
      IsFiniteMeasure (selectedPlaneVertexInput (shape l) words col v).variation :=
    hFin (s.fields v) (s.sources v) (hsFields v) (s.fields_even v) (hSources v)
      (l.val v) (fun k => col (s.sourceSlots.symm ⟨v,k⟩))
  have hRowAt (col : Fin (n+1) → Fin 3) (l : L) :=
    hRows.1 (packet9RouteBVacuumShapeFibreEquiv d owner l).val col
  have hIntAt (col : Fin (n+1) → Fin 3) (l : L) := hRows.2 (shape l) col
  have hPF := packet9RouteB_planeAllocation_eq_rootedFourier_of_integrable D g j hz d owner words a k
    hFinAt hRowAt (fun col l H => hIntAt col l H) b w
  rw [hPF, hLF]
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro col _
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  let η : Fin (n+1) → ReferenceSamplingPlane := Fin.cons (-∑ l, p l) p
  let F (l : Fin (n+1)) := (𝓕⁻ (J col l) : 𝓢(ReferenceSamplingPlane, ℂ))
  let W := ∏ l, F l (η l)
  by_cases hW : W = 0
  · dsimp only [W,F,J,η] at hW
    simp only [hW, zero_mul, mul_zero]
  have hη : ∑ l, η l = 0 := by simp [η, Fin.sum_univ_succ]
  have hBand' (l : Fin (n+1)) : ‖referenceWickAngularMomentum (η l)‖ ≤ band :=
    (packet9RouteB_profileAngularMomentum_le ha k _ l (η l)
      (Finset.prod_ne_zero_iff.mp hW l (Finset.mem_univ l))).trans hBand
  let sign := (-1 : ℂ)^(n+1)
  let price := ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2
  let factor := selectedPlaneOccurrenceFactor s
  let factorials := ((r+1).factorial : ℂ)⁻¹ * ∏ v, ((s.sources v).factorial : ℂ)
  let normalization := jetKernelOneStepDatumNormalization d.family
  have hPlaneMul (z : ℂ) :
      (sign * price) * (W * (factor * (A.wickSign * z))) =
        (sign * W * A.wickSign) * ((price * factor) * z) := by ring
  have hLatticeMul (z : ℂ) :
      ((sign * factorials) * (normalization * A.wickSign)) * (W * z) =
        (sign * W * A.wickSign) * ((factorials * normalization) * z) := by ring
  rw [hPlaneMul, hLatticeMul]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  · have hm := vacuumRootedMatching_fourier_eq_plane_of_incoming
      (D₀ := D₀) (g := g) (j := j) (hz := hz) (s := s) (b := b) (w := w) (σ := σ)
      (col := col) (U := U) (B := words) (η := η) (hη := hη)
      band hBand' hFields hLine hRaw
      (fun v β c hn => hNeutral _ _ (hsFields v) (s.fields_even v) (hSources v) β c hn)
      (fun v β c => hFin _ _ (hsFields v) (s.fields_even v) (hSources v) β c)
      hIncoming hc hChild
    have hc' := hc
    dsimp only [A, s, zero] at hc'
    simp only [ite_eq_left hc']
    rw [hd] at hm
    refine Eq.trans ?_ hm.symm
    congr 1
    apply Finset.sum_congr rfl
    intro ω _
    let E := Equiv.piCurry (fun (v : Fin (s.r+1)) (_ : Fin (s.fields v)) => JetMultiIndex)
    rw [← E.sum_comp]
    apply Finset.sum_congr rfl
    intro δ _
    have hLeg (v : Fin (s.r+1)) (l : Fin (s.fields v)) :
        vacuumMatchingLegs D σ ω (δ ∘ pick) (pick.symm ⟨v,l⟩) =
          ((vacuumMatchingLegs D σ ω (fun _ => JetMultiIndex.zero) (pick.symm ⟨v,l⟩)).1, E δ v l) := by
      have hGet := pick.apply_symm_apply ⟨v,l⟩
      rcases hSlot : pick.symm ⟨v,l⟩ with t | t | t
      · simp only [hSlot, vacuumMatchingLegs, Function.comp_apply] at hGet ⊢
        exact congrArg (fun u : Σ i, Fin (s.fields i) => (_, δ u)) hGet
      · simp only [hSlot, vacuumMatchingLegs, Function.comp_apply] at hGet ⊢
        exact congrArg (fun u : Σ i, Fin (s.fields i) => (_, δ u)) hGet
      · exact t.elim0
    dsimp only [pick, s, zero] at hLeg
    simp only [hLeg]
    rfl
  · have hc' := hc
    dsimp only [A, s, zero] at hc'
    simp only [hc', planeRoutedReadoutTerm, ite_false, dite_false, Finset.sum_const_zero, mul_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
