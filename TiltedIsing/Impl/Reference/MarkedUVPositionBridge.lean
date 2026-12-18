-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedMarkedUVEndpoint
public import TiltedIsing.Impl.Reference.PositionShellAssembly
public import TiltedIsing.Impl.Reference.NativeUVWordFamily
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneLimit
import Mathlib.Tactic

/-! # The marked UV measures in the native one-source position carrier -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Rows in the ordinary input sector vanish. The one-source sector retains
the bare contact and every pinned UV order, degree, and ordered colour. -/
abbrev MarkedUVPositionIndex : Fin 2 → Type :=
  fun _ => Unit ⊕ NativeUVMarkedIndex

/-- Exterior degrees carried by the marked UV position labels. -/
abbrev markedUVPositionDegree : (m : Fin 2) → MarkedUVPositionIndex m → ℕ :=
  fun _ l => Sum.elim (fun _ => 2) (fun q => q.1.val) l

/-- The marked UV family uses the same degree, colour, derivative, and
single-source-slot data as the native position shell. -/
abbrev markedUVPositionLabels (G : AdaptedInfraredCutoffData) (w : ℤˣ) :
    NativePositionWordLabels (MarkedUVPositionIndex) where
  degree := markedUVPositionDegree
  colors := fun _ l => match l with
    | Sum.inl _ => nativePositionLocalPairColors (decide (w = 1))
    | Sum.inr q => q.2.2
  directions := fun _ _ _ => []
  even := fun _ l => match l with
    | Sum.inl _ => even_two
    | Sum.inr q => q.1.property.2
  positive := fun _ l => match l with
    | Sum.inl _ => Nat.zero_lt_two
    | Sum.inr q => lt_of_lt_of_le (by decide : 0 < 2) q.1.property.1

/-- The raw source insertion as signed measure rows. Each row has exactly
one distinguished source coordinate, including the zero-order contact. -/
noncomputable def markedUVPositionSeed (G : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) : NativePositionWords (markedUVPositionLabels G w) :=
    by
  classical
  let p := packet7C3Parameters G
  let z := g / (p.discriminant : ℂ)
  let c : ℂ := (((packet7InitialRadius G / 2) * p.sqrtDisc : ℝ) : ℂ)⁻¹
  let V := fun f (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool) =>
    markedUVOrders G w f hf.1 β
  intro m l
  by_cases hzero : m.val = 0
  · have hm : m = 0 := Fin.ext hzero
    subst m
    exact 0
  · have honeval : m.val = 1 := by omega
    have hm : m = 1 := Fin.ext honeval
    subst m
    cases l with
    | inl u => exact VectorMeasure.dirac 0 c
    | inr q => exact nativeUVMarkedMeasure z c V q

/-- The calibrated source rows divide the full raw insertion by the
incoming zero-momentum density once, as in the W1 marked-flow convention. -/
noncomputable def selectedMarkedUVPositionSeed (G : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) : NativePositionWords (markedUVPositionLabels G w) :=
  fun m l => (packet7C3ComplexOutgoingDensity G g 0 w)⁻¹ •
    markedUVPositionSeed G g w m l

theorem markedUVPositionSeed_contact (G : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) :
    markedUVPositionSeed G g w 1 (Sum.inl ()) =
      VectorMeasure.dirac 0
        (((packet7InitialRadius G / 2) * (packet7C3Parameters G).sqrtDisc : ℝ) : ℂ)⁻¹ := by
  rfl

theorem markedUVPositionSeed_word (G : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (q : NativeUVMarkedIndex) :
    markedUVPositionSeed G g w 1 (Sum.inr q) =
      nativeUVMarkedMeasure (g / ((packet7C3Parameters G).discriminant : ℂ))
        (((packet7InitialRadius G / 2) * (packet7C3Parameters G).sqrtDisc : ℝ) : ℂ)⁻¹
        (fun f hf β => markedUVOrders G w f hf.1 β) q := by
  rfl

theorem selectedMarkedUVPositionSeed_contact (G : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) :
    selectedMarkedUVPositionSeed G g w 1 (Sum.inl ()) =
      VectorMeasure.dirac 0
        ((packet7C3ComplexOutgoingDensity G g 0 w)⁻¹ *
          ((((packet7InitialRadius G / 2) * (packet7C3Parameters G).sqrtDisc : ℝ) : ℂ)⁻¹)) := by
  rw [selectedMarkedUVPositionSeed, markedUVPositionSeed_contact, vectorMeasure_smul_dirac]

theorem selectedMarkedUVPositionSeed_word (G : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (q : NativeUVMarkedIndex) :
    selectedMarkedUVPositionSeed G g w 1 (Sum.inr q) =
      nativeUVMarkedMeasure (g / ((packet7C3Parameters G).discriminant : ℂ))
        ((packet7C3ComplexOutgoingDensity G g 0 w)⁻¹ *
          (((packet7InitialRadius G / 2) * (packet7C3Parameters G).sqrtDisc : ℝ) : ℂ)⁻¹)
        (fun f hf β => markedUVOrders G w f hf.1 β) q := by
  rw [selectedMarkedUVPositionSeed, markedUVPositionSeed_word]
  let z := g / ((packet7C3Parameters G).discriminant : ℂ)
  let c : ℂ := (((packet7InitialRadius G / 2) *
    (packet7C3Parameters G).sqrtDisc : ℝ) : ℂ)⁻¹
  let V := fun f (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool) =>
    markedUVOrders G w f hf.1 β
  change (packet7C3ComplexOutgoingDensity G g 0 w)⁻¹ •
      ((z ^ (q.2.1 + 1) * c) • V q.1.val q.1.property q.2.2 (q.2.1 + 1)) =
    (z ^ (q.2.1 + 1) *
      ((packet7C3ComplexOutgoingDensity G g 0 w)⁻¹ * c)) •
        V q.1.val q.1.property q.2.2 (q.2.1 + 1)
  have hcoef : (packet7C3ComplexOutgoingDensity G g 0 w)⁻¹ *
      (z ^ (q.2.1 + 1) * c) =
      z ^ (q.2.1 + 1) *
        ((packet7C3ComplexOutgoingDensity G g 0 w)⁻¹ * c) := by
    ring
  rw [smul_smul, hcoef]

/-- The marked endpoint readout reconstructed from the actual position rows.
The contact occupies the distinguished source sector, and each positive row
is indexed by its UV order, degree, and ordered colour. -/
noncomputable def markedUVPositionEndpointReadout
    (G : AdaptedInfraredCutoffData) (w : ℤˣ)
    (U : NativePositionWords (markedUVPositionLabels G w)) : JetKernel G.shell.p := by
  classical
  let bare : MarkedMeasures
    | 2, β => if β = nativePositionLocalPairColors (decide (w = 1)) then
        U 1 (Sum.inl ()) else 0
    | _, _ => 0
  exact (markedUVRead G bare).add (JetKernel.tsum fun r : ℕ =>
    markedUVRead G fun f β =>
      if hf : 2 ≤ f ∧ Even f then
        U 1 (Sum.inr ⟨⟨f, hf⟩, r, β⟩)
      else 0)

/-- The position-word readout is exactly the marked C.3 `JetKernel` seed.
This is the representation bridge used by the marked depth-one input. -/
theorem markedUVPositionEndpointReadout_seed (G : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) :
    markedUVPositionEndpointReadout G w (markedUVPositionSeed G g w) =
      markedUVRaw G g w := by
  classical
  let leftBare : MarkedMeasures
    | 2, β => if β = nativePositionLocalPairColors (decide (w = 1)) then
        markedUVPositionSeed G g w 1 (Sum.inl ()) else 0
    | _, _ => 0
  let rightBare : MarkedMeasures
    | 2, β => if β = nativePositionLocalPairColors (decide (w = 1)) then
        VectorMeasure.dirac 0
          (((packet7InitialRadius G / 2) *
            (packet7C3Parameters G).sqrtDisc : ℝ) : ℂ)⁻¹
      else 0
    | _, _ => 0
  have hbare : leftBare = rightBare := by
    funext f β
    cases f with
    | zero => simp [leftBare, rightBare]
    | succ f =>
      cases f with
      | zero => simp [leftBare, rightBare]
      | succ f =>
        cases f with
        | zero =>
          by_cases hb : β = nativePositionLocalPairColors (decide (w = 1))
          · subst β
            simp [leftBare, rightBare, markedUVPositionSeed_contact]
            rfl
          · simp [leftBare, rightBare, hb]
        | succ f => simp [leftBare, rightBare]
  unfold markedUVPositionEndpointReadout markedUVRaw
  change (markedUVRead G leftBare).add
      (JetKernel.tsum fun r => markedUVRead G (fun f β =>
        if hf : 2 ≤ f ∧ Even f then
          markedUVPositionSeed G g w 1 (Sum.inr ⟨⟨f, hf⟩, r, β⟩)
        else 0)) =
    (markedUVRead G rightBare).add
    (JetKernel.tsum fun r => markedUVRead G (fun f β =>
      if hf : 2 ≤ f ∧ Even f then
        nativeUVMarkedMeasure (g /
          ((packet7C3Parameters G).discriminant : ℂ))
          (((packet7InitialRadius G / 2) *
            (packet7C3Parameters G).sqrtDisc : ℝ) : ℂ)⁻¹
          (fun f hf β => markedUVOrders G w f hf.1 β)
          ⟨⟨f, hf⟩, r, β⟩
      else 0))
  rw [hbare]
  rfl

/-- Each positive marked position row is the finite-period coordinate limit
selected by the compact C.3 diagonal, with the source pin fixed at `.inr 0`.
The period and upper cutoff advance together along `referencePlanar_side`. -/
theorem markedUVPositionSeed_finitePeriodCoordinate_tendsto
    (G : AdaptedInfraredCutoffData) (w : ℤˣ) (f : ℕ) (hf : 2 ≤ f)
    (β : Fin f → Bool × Bool) (r : ℕ) :
    Tendsto (fun k : ℕ =>
      let L := referencePlanar_side k
      letI : Fact (0 < L) := ⟨referencePlanar_side_pos k⟩
      VectorMeasure.etvDist (markedUVOrders G w f hf β (r+1))
        (nativeUVC3TopCoefficient L (packet7InitialRadius G / 2)
          (referencePlanar_side_pos k) (packet7C3PositionScale_pos G)
          ⟨1, by norm_num⟩ 0 k (r+1) (fun _ : Fin 1 => decide (w = 1)) β (.inr 0)))
      atTop (𝓝 0) := by
  classical
  let s := packet7InitialRadius G / 2
  let K := Set.Icc s s
  let v : K := ⟨s, le_rfl, le_rfl⟩
  have hp : K ⊆ Set.Ioi 0 := fun _ hx => (packet7C3PositionScale_pos G).trans_le hx.1
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have he : 0 < ε := by unfold ε; positivity
  have hs : Real.sqrt 1000 * ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  let H := nativeUVC3Top_planeDiagonal_on_compact K isCompact_Icc hp ε he hs top
  let h := H.choose_spec.2.choose_spec.2 f 1 hf
    (fun _ => decide (w = 1)) β (.inr 0)
  have hdiag := h.choose_spec.choose_spec.choose_spec.2.2.2 v (r+1)
  simpa only [markedUVOrders, v, s, top] using hdiag

/-- The same finite-period limit holds for the selected one-mark row after
the single outgoing-density calibration is included in its scalar weight. -/
theorem selectedMarkedUVPositionSeed_finitePeriodCoordinate_tendsto
    (G : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (f : ℕ)
    (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool) (r : ℕ) :
    Tendsto (fun k : ℕ =>
      let L := referencePlanar_side k
      letI : Fact (0 < L) := ⟨referencePlanar_side_pos k⟩
      VectorMeasure.etvDist
        (selectedMarkedUVPositionSeed G g w 1 (Sum.inr ⟨⟨f, hf⟩, r, β⟩))
        (((g / ((packet7C3Parameters G).discriminant : ℂ))^(r+1) *
          ((packet7C3ComplexOutgoingDensity G g 0 w)⁻¹ *
            (((packet7InitialRadius G / 2) *
              (packet7C3Parameters G).sqrtDisc : ℝ) : ℂ)⁻¹)) •
          nativeUVC3TopCoefficient L (packet7InitialRadius G / 2)
            (referencePlanar_side_pos k) (packet7C3PositionScale_pos G)
            ⟨1, by norm_num⟩ 0 k (r+1)
            (fun _ : Fin 1 => decide (w = 1)) β (.inr 0)))
      atTop (𝓝 0) := by
  classical
  let s := packet7InitialRadius G / 2
  let c : ℂ := (((packet7InitialRadius G / 2) *
    (packet7C3Parameters G).sqrtDisc : ℝ) : ℂ)⁻¹
  let u := g / ((packet7C3Parameters G).discriminant : ℂ)
  let a := packet7C3ComplexOutgoingDensity G g 0 w
  let A : ℂ := u^(r+1) * (a⁻¹ * c)
  have hraw := markedUVPositionSeed_finitePeriodCoordinate_tendsto G w f hf.1 β r
  have hscaled : Tendsto (fun k : ℕ =>
      letI : Fact (0 < referencePlanar_side k) := ⟨referencePlanar_side_pos k⟩
      (‖A‖₊ : ℝ≥0∞) * VectorMeasure.etvDist
        (markedUVOrders G w f hf.1 β (r+1))
        (nativeUVC3TopCoefficient (referencePlanar_side k) s
          (referencePlanar_side_pos k) (packet7C3PositionScale_pos G)
          ⟨1, by norm_num⟩ 0 k (r+1)
          (fun _ : Fin 1 => decide (w = 1)) β (.inr 0))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (a := (‖A‖₊ : ℝ≥0∞)) hraw (Or.inr ENNReal.coe_ne_top)
  have hdist (k : ℕ) :
      letI : Fact (0 < referencePlanar_side k) := ⟨referencePlanar_side_pos k⟩
      VectorMeasure.etvDist (A • markedUVOrders G w f hf.1 β (r+1))
        (A • nativeUVC3TopCoefficient (referencePlanar_side k) s
          (referencePlanar_side_pos k) (packet7C3PositionScale_pos G)
          ⟨1, by norm_num⟩ 0 k (r+1)
          (fun _ : Fin 1 => decide (w = 1)) β (.inr 0)) =
      (‖A‖₊ : ℝ≥0∞) * VectorMeasure.etvDist
        (markedUVOrders G w f hf.1 β (r+1))
        (nativeUVC3TopCoefficient (referencePlanar_side k) s
          (referencePlanar_side_pos k) (packet7C3PositionScale_pos G)
          ⟨1, by norm_num⟩ 0 k (r+1)
          (fun _ : Fin 1 => decide (w = 1)) β (.inr 0)) := by
    unfold VectorMeasure.etvDist
    rw [← smul_sub, VectorMeasure.variation_smul, Measure.smul_apply,
      ENNReal.smul_def, smul_eq_mul]
  have hcal : selectedMarkedUVPositionSeed G g w 1
      (Sum.inr ⟨⟨f, hf⟩, r, β⟩) =
        A • markedUVOrders G w f hf.1 β (r+1) := by
    rw [selectedMarkedUVPositionSeed_word]
    change (u^(r+1) * (a⁻¹ * c)) • markedUVOrders G w f hf.1 β (r+1) =
      A • markedUVOrders G w f hf.1 β (r+1)
    rfl
  have hresult : Tendsto (fun k : ℕ =>
      letI : Fact (0 < referencePlanar_side k) := ⟨referencePlanar_side_pos k⟩
      VectorMeasure.etvDist (A • markedUVOrders G w f hf.1 β (r+1))
        (A • nativeUVC3TopCoefficient (referencePlanar_side k) s
          (referencePlanar_side_pos k) (packet7C3PositionScale_pos G)
          ⟨1, by norm_num⟩ 0 k (r+1)
          (fun _ : Fin 1 => decide (w = 1)) β (.inr 0))) atTop (𝓝 0) := by
    refine hscaled.congr fun k => ?_
    rw [hdist k]
  have hAeq : A = (g / ((packet7C3Parameters G).discriminant : ℂ))^(r+1) *
      ((packet7C3ComplexOutgoingDensity G g 0 w)⁻¹ *
        (((packet7InitialRadius G / 2) *
          (packet7C3Parameters G).sqrtDisc : ℝ) : ℂ)⁻¹) := by
    dsimp [A, u, a, c]
  rw [hcal]
  rw [← hAeq]
  exact hresult

end TiltedIsing.Impl.Reference.Packet7R1
