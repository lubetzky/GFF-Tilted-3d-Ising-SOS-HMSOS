-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Data.ENNReal.Operations
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union

/-! # A common period threshold from the frozen inputs of one finite net -/

public section

open Filter Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- Given a finite net of actual inputs and a fixed-depth input comparison,
one maximum of the frozen-input thresholds controls the entire family. -/
theorem exists_periodThreshold_of_forcing_finiteNet
    {G X : Type*} (K : Set G) (Q : Finset K) (Y : K → X)
    (dist : X → X → ℝ≥0∞) (forcing : ℝ → K → X → ℝ≥0∞)
    (C ε η : ℝ≥0∞)
    (hNet : ∀ g : K, ∃ q ∈ Q, dist (Y g) (Y q) ≤ ε)
    (hFrozen : ∀ q ∈ Q, ∀ᶠ L : ℝ in atTop, ∀ g : K, forcing L g (Y q) ≤ η)
    (hInput : ∀ᶠ L : ℝ in atTop, ∀ g : K, ∀ q ∈ Q,
      forcing L g (Y g) ≤ C * dist (Y g) (Y q) + forcing L g (Y q)) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ g : K, forcing L g (Y g) ≤ C * ε + η := by
  classical
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.mp hInput
  have hEach (q : K) (hq : q ∈ Q) :
      ∃ A : ℝ, ∀ L ≥ A, ∀ g : K, forcing L g (Y q) ≤ η :=
    eventually_atTop.mp (hFrozen q hq)
  choose A hA using hEach
  let thresholds := insert L₁ (Q.attach.image fun q => A q.val q.property)
  have hne : thresholds.Nonempty := Finset.insert_nonempty _ _
  let L₀ := thresholds.max' hne
  refine ⟨L₀, fun L hL g => ?_⟩
  obtain ⟨q, hq, hDist⟩ := hNet g
  have hBase : L₁ ≤ L₀ := Finset.le_max' thresholds _ (Finset.mem_insert_self _ _)
  have hCenter : A q hq ≤ L₀ := Finset.le_max' thresholds _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨⟨q, hq⟩, Finset.mem_attach _ _, rfl⟩))
  exact (hL₁ L (hBase.trans hL) g q hq).trans
    (add_le_add (mul_le_mul' le_rfl hDist) (hA q hq L (hCenter.trans hL) g))

/-- A finite net of inputs and finite nets of shell parameters give a
finite net of actual outputs. In each nonempty intersection of net
cells, choose an activity from that intersection as the output center. -/
theorem exists_output_finiteNet_of_frozen_comparisons
    {G X Y : Type*} (K : Set G) (U : K → X) (F : K → X → Y)
    (dX : X → X → ℝ≥0∞) (dY : Y → Y → ℝ≥0∞) (dP : K → K → ℝ≥0∞)
    (C ε η : ℝ≥0∞)
    (hY : ∀ a b c, dY a c ≤ dY a b + dY b c)
    (hSym : ∀ a b, dP a b = dP b a)
    (hTriangle : ∀ a b c, dP a c ≤ dP a b + dP b c)
    (Q : Finset K) (hNet : ∀ a : K, ∃ q ∈ Q, dX (U a) (U q) ≤ ε)
    (hPar : ∀ δ > 0, ∃ A : Finset K, ∀ a : K, ∃ c ∈ A, dP a c ≤ δ)
    (hFrozen : ∀ q ∈ Q, ∃ δ > 0, ∀ a b : K,
      dP a b ≤ δ + δ → dY (F a (U q)) (F b (U q)) ≤ η)
    (hInput : ∀ a : K, ∀ q ∈ Q, dX (U a) (U q) ≤ ε →
      dY (F a (U a)) (F a (U q)) ≤ C * ε ∧
        dY (F a (U q)) (F a (U a)) ≤ C * ε) :
    ∃ Q' : Finset K, ∀ a : K, ∃ b ∈ Q',
      dY (F a (U a)) (F b (U b)) ≤ C * ε + η + C * ε := by
  classical
  choose δ hδ hCont using hFrozen
  have hCover (q : Q) :
      ∃ A : Finset K, ∀ a : K, ∃ c ∈ A, dP a c ≤ δ q.val q.property :=
    hPar _ (hδ q.val q.property)
  choose A hA using hCover
  let cell (q : Q) (c b : K) : Prop :=
    dX (U b) (U q.val) ≤ ε ∧ dP b c ≤ δ q.val q.property
  let center (q : Q) (c : A q) : K :=
    if h : ∃ b, cell q c.val b then h.choose else c.val
  let Q' := Q.attach.biUnion (fun q => (A q).attach.image (center q))
  refine ⟨Q', fun a => ?_⟩
  obtain ⟨q, hq, haq⟩ := hNet a
  let q' : Q := ⟨q, hq⟩
  obtain ⟨c, hc, hac⟩ := hA q' a
  let c' : A q' := ⟨c, hc⟩
  let b := center q' c'
  have he : ∃ t, cell q' c'.val t := ⟨a, haq, hac⟩
  have hb : cell q' c'.val b := by
    dsimp only [b, center]
    rw [dite_eq_left he]
    exact he.choose_spec
  refine ⟨b, Finset.mem_biUnion.mpr ⟨q', Finset.mem_attach _ _,
    Finset.mem_image.mpr ⟨c', Finset.mem_attach _ _, rfl⟩⟩, ?_⟩
  have hab : dP a b ≤ δ q hq + δ q hq :=
    (hTriangle a c b).trans (add_le_add hac (by rw [hSym c b]; exact hb.2))
  have h₁ := (hInput a q hq haq).1
  have h₂ := hCont q hq a b hab
  have h₃ := (hInput b q hq hb.1).2
  exact (hY _ (F b (U q)) _).trans
    (add_le_add ((hY _ (F a (U q)) _).trans (add_le_add h₁ h₂)) h₃)

end TiltedIsing.Impl.Reference.Packet7R1
