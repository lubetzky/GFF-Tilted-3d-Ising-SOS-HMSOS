-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVSeedComparison

/-! # Common ordinary and marked labels for transporting a column -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

universe u

/-- Index the ordinary and marked words by their respective input labels. -/
abbrev nativeColumnSectorIndex (α β : Type u) : Fin 2 → Type u :=
  Fin.cases α (fun _ => β)

/-- Retrieve the degree from the corresponding input sector. -/
@[expose] def nativeColumnSectorDegree {α β : Type u} (f : α → ℕ) (g : β → ℕ) :
    ∀ m, nativeColumnSectorIndex α β m → ℕ :=
  Fin.cases (motive := fun m => nativeColumnSectorIndex α β m → ℕ) f (fun _ => g)

/-- Use the ordinary prefix's labels in sector zero and the current column's
labels in sector one. The ordered words and derivative lists are inherited. -/
@[expose] def nativeColumnLabels {I J : Fin 2 → Type u}
    (ordinary : NativePositionWordLabels I) (marked : NativePositionWordLabels J) :
    NativePositionWordLabels (nativeColumnSectorIndex (I 0) (J 1)) where
  degree := nativeColumnSectorDegree (ordinary.degree 0) (marked.degree 1)
  colors := Fin.cases (ordinary.colors 0) (fun _ => marked.colors 1)
  directions := Fin.cases (ordinary.directions 0) (fun _ => marked.directions 1)
  even := Fin.cases (ordinary.even 0) (fun _ => marked.even 1)
  positive := Fin.cases (ordinary.positive 0) (fun _ => marked.positive 1)

/-- Join the actual ordinary input and the marked column at a single depth. -/
@[expose] def nativeColumnWords {I J : Fin 2 → Type u}
    (ordinary : NativePositionWordLabels I) (marked : NativePositionWordLabels J)
    (u : ∀ l : I 0, VectorMeasure ((Fin (ordinary.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (v : ∀ l : J 1, VectorMeasure ((Fin (marked.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ) :
    NativePositionWords (nativeColumnLabels ordinary marked) := by
  refine Fin.cases (motive := fun m => ∀ l : nativeColumnSectorIndex (I 0) (J 1) m,
    VectorMeasure ((Fin ((nativeColumnLabels ordinary marked).degree m l) ⊕ Fin m.val) → ℝ × ℝ) ℂ)
    u ?_
  intro j
  obtain rfl : j = 0 := Fin.eq_zero j
  exact v

/-- The initial column keeps every UV word and uses a separate label for
the signed coincidence atom subtracted by the finite-period calibration. -/
@[expose] def nativeInitialColumnLabels (χ : Bool) :
    NativePositionWordLabels (Fin.cases PEmpty fun _ => NativeUVMarkedIndex ⊕ Unit) where
  degree := Fin.cases (fun i => i.elim) (fun _ => Sum.elim (fun l => l.1.val) fun _ => 2)
  colors := Fin.cases (fun i => i.elim) (fun _ l =>
    match l with
    | .inl a => a.2.2
    | .inr _ => nativePositionLocalPairColors χ)
  directions := fun _ _ _ => []
  even := Fin.cases (fun i => i.elim) (fun _ l =>
    match l with
    | .inl a => a.1.property.2
    | .inr _ => even_two)
  positive := Fin.cases (fun i => i.elim) (fun _ l =>
    match l with
    | .inl a => zero_lt_two.trans_le a.1.property.1
    | .inr _ => two_pos)

/-- The marked UV family on the labels for the calibrated initial column. -/
@[expose] noncomputable def nativeInitialColumnWords (χ : Bool)
    (v : ∀ a : NativeUVMarkedIndex, VectorMeasure ((Fin a.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (γ : ℂ) :
    ∀ l : NativeUVMarkedIndex ⊕ Unit,
      VectorMeasure ((Fin ((nativeInitialColumnLabels χ).degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ
  | .inl a => v a
  | .inr _ => VectorMeasure.dirac 0 γ

/-- The appended UV atom and positive-order words converge in the mass of
the initial column's actual shared label set. -/
theorem nativeInitialColumnWords_tendsto_of_uv_and_atom
    (χ : Bool) (T : ℝ → ℝ) (κ ρ : ℝ)
    (U : ℝ → ∀ a : NativeUVMarkedIndex, VectorMeasure ((Fin a.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (V : ∀ a : NativeUVMarkedIndex, VectorMeasure ((Fin a.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (γ : ℝ → ℂ) (γP : ℂ) (hγ : Tendsto γ atTop (𝓝 γP))
    (hT : ∀ᶠ L in atTop, 0 < T L)
    (hUV : Tendsto (fun L => nativeJetFamilyMassAt (fun a : NativeUVMarkedIndex => a.1.val)
      (T L) κ ρ 1 1 (fun _ _ => []) (U L - V)) atTop (𝓝 0)) :
    let labels := nativeInitialColumnLabels χ
    Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 1) (T L) κ ρ 1 1 (labels.directions 1)
      (nativeInitialColumnWords χ (U L) (γ L) - nativeInitialColumnWords χ V γP)) atTop (𝓝 0) := by
  intro labels
  refine (nativeUVCalibratedSeed_tendsto_with_atom T κ ρ U V γ γP hγ hT hUV).congr' ?_
  filter_upwards [hT] with L hL
  have hRT : 0 < (1 : ℝ) * T L := by simpa only [one_mul] using hL
  letI : Fact (0 < (1 : ℝ)*T L) := ⟨hRT⟩
  simp only [nativeJetFamilyMassAt, dite_eq_left hRT, nativeJetFamilyMass]
  let mass (l : NativeUVMarkedIndex ⊕ Unit) :=
    nativeJetMass (T L) κ ρ 1 1 (labels.directions 1 l)
      ((nativeInitialColumnWords χ (U L) (γ L) - nativeInitialColumnWords χ V γP) l)
  change _ = ∑' l : NativeUVMarkedIndex ⊕ Unit, mass l
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
