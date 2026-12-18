-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ScalarMarkedCard
public import TiltedIsing.Impl.RG.ScalarMarkedComparison
import Mathlib.Tactic

/-! # The scalar order-two marked comparison

This module converts the scalar statement's weighted row masses at `q = 0` to the two-source
multiplier estimate. The rowwise Fourier estimate is the 
`packet8SignedShellMultiplier_bounds_of_connectingWeight`.
-/

@[expose] public section

open MeasureTheory
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Reference
open scoped ENNReal NNReal

noncomputable section

namespace TiltedIsing.Impl.RG.Weak51

local notation "P" => ReferenceSamplingPlane
local notation "Z" => ℤ × ℤ

/-- The unique-coordinate chart on one relative displacement. -/
def packet9ScalarFinOneEquiv (X : Type*) [MeasurableSpace X] : (Fin 1 → X) ≃ᵐ X :=
  MeasurableEquiv.funUnique (Fin 1) X

@[simp] theorem packet9ScalarFinOneEquiv_apply {X : Type*} [MeasurableSpace X]
    (u : Fin 1 → X) : packet9ScalarFinOneEquiv X u = u 0 := rfl

/-- Counting measure is preserved by a measurable equivalence. -/
theorem packet9Scalar_count_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) : (Measure.count : Measure X).map e = Measure.count := by
  ext s hs
  rw [Measure.map_apply e.measurable hs]
  rw [Measure.count_apply hs, Measure.count_apply (hs.preimage e.measurable)]
  exact_mod_cast Set.encard_preimage_of_bijective e.bijective s

/-- The real weighted density of one order-two row. -/
def packet9ScalarMarkedRowWeight {X : Type} [MeasurableSpace X] [AddZeroClass X]
    (G : Packet9ScalarGroups 1 X) (κ s : ℝ) (t : Fin G.count)
    (c : Fin 2 → Fin 3) (u : Fin 1 → X) : ℝ :=
  Real.exp (κ * Real.sqrt (s * ‖G.position (u 0)‖)) * ‖(G.row t c).density u‖

/-- A finite row mass makes its real weighted density integrable. -/
theorem packet9ScalarMarkedRowWeight_integrable {X : Type} [MeasurableSpace X] [AddZeroClass X]
    (G : Packet9ScalarGroups 1 X) (κ s B : ℝ) (t : Fin G.count)
    (c : Fin 2 → Fin 3) (hB : G.mass κ s ≤ ENNReal.ofReal B) :
    Integrable (packet9ScalarMarkedRowWeight G κ s t c) (G.row t c).base := by
  classical
  let R := G.row t c
  let f := packet9ScalarMarkedRowWeight G κ s t c
  have hp : Measurable (fun u : Fin 1 → X => G.position (u 0)) :=
    G.position_measurable.comp (measurable_pi_apply 0)
  have hd : Measurable R.density := R.measurable_density
  have hfmeas : Measurable f := by
    change Measurable (fun u => Real.exp (κ * Real.sqrt (s * ‖G.position (u 0)‖)) *
      ‖R.density u‖)
    fun_prop
  let term : Fin G.count → (Fin 2 → Fin 3) → ℝ≥0∞ := fun t' c' =>
    ∫⁻ u, ENNReal.ofReal (Real.exp (κ * Real.sqrt
      (s * Metric.diam (insert 0 (Set.range (G.position ∘ u)))))) *
        ‖(G.row t' c').density u‖ₑ ∂(G.row t' c').base
  have hrow : term t c ≤ G.mass κ s := by
    change term t c ≤ ∑ t', ∑ c', term t' c'
    calc
      term t c ≤ ∑ c', term t c' :=
        Finset.single_le_sum (f := term t) (fun _ _ => bot_le)
          (Finset.mem_univ c)
      _ ≤ ∑ t', ∑ c', term t' c' :=
        Finset.single_le_sum (f := fun t' => ∑ c', term t' c')
          (fun _ _ => Finset.sum_nonneg fun _ _ => bot_le) (Finset.mem_univ t)
      _ = G.mass κ s := rfl
  have hpoint (u : Fin 1 → X) :
      ENNReal.ofReal (f u) = ENNReal.ofReal (Real.exp (κ * Real.sqrt
        (s * Metric.diam (insert 0 (Set.range (G.position ∘ u)))))) * ‖R.density u‖ₑ := by
    simp only [f, packet9ScalarMarkedRowWeight, R, packet9ScalarSingletonDiameter]
    rw [ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
    simp
  have hne : (∫⁻ u, ENNReal.ofReal (f u) ∂R.base) ≠ ∞ := by
    have hlt : (∫⁻ u, ENNReal.ofReal (f u) ∂R.base) < ∞ := by
      calc
        _ = term t c := by
          apply lintegral_congr
          intro u
          exact hpoint u
        _ ≤ G.mass κ s := hrow
        _ ≤ ENNReal.ofReal B := hB
        _ < ∞ := ENNReal.ofReal_lt_top
    exact ne_of_lt hlt
  have hnonneg : 0 ≤ᵐ[R.base] f := Filter.Eventually.of_forall fun u => by
    dsimp [f, packet9ScalarMarkedRowWeight]
    positivity
  have hInt : Integrable f R.base :=
    (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hfmeas.aestronglyMeasurable
      hnonneg).mp (by simpa [f] using hne)
  simpa [f] using hInt

/-- Convert one real row integral back to its extended-real mass summand. -/
theorem packet9ScalarMarkedRowWeight_integral_eq {X : Type} [MeasurableSpace X] [AddZeroClass X]
    (G : Packet9ScalarGroups 1 X) (κ s B : ℝ) (t : Fin G.count)
    (c : Fin 2 → Fin 3) (hB : G.mass κ s ≤ ENNReal.ofReal B) :
    ENNReal.ofReal (∫ u, packet9ScalarMarkedRowWeight G κ s t c u ∂(G.row t c).base) =
      ∫⁻ u, ENNReal.ofReal (Real.exp (κ * Real.sqrt
        (s * Metric.diam (insert 0 (Set.range (G.position ∘ u)))))) *
          ‖(G.row t c).density u‖ₑ ∂(G.row t c).base := by
  have hInt := packet9ScalarMarkedRowWeight_integrable G κ s B t c hB
  rw [ofReal_integral_eq_lintegral_ofReal hInt
    (Filter.Eventually.of_forall fun u => mul_nonneg (le_of_lt (Real.exp_pos _)) (norm_nonneg _))]
  apply lintegral_congr
  intro u
  have hpoint (u : Fin 1 → X) :
      ENNReal.ofReal (packet9ScalarMarkedRowWeight G κ s t c u) =
        ENNReal.ofReal (Real.exp (κ * Real.sqrt
          (s * Metric.diam (insert 0 (Set.range (G.position ∘ u)))))) *
          ‖(G.row t c).density u‖ₑ := by
    simp only [packet9ScalarMarkedRowWeight, packet9ScalarSingletonDiameter]
    rw [ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _))]
    simp
  exact hpoint u

/-- The scalar group's weighted mass is the real sum of its rowwise weighted integrals. -/
theorem packet9ScalarGroups_weightedMass_eq {X : Type} [MeasurableSpace X] [AddZeroClass X]
    (G : Packet9ScalarGroups 1 X) (κ s B : ℝ)
    (hB : G.mass κ s ≤ ENNReal.ofReal B) :
    ENNReal.ofReal (∑ t, ∑ c, ∫ u, packet9ScalarMarkedRowWeight G κ s t c u
      ∂(G.row t c).base) = G.mass κ s := by
  classical
  dsimp [Packet9ScalarGroups.mass]
  rw [ENNReal.ofReal_sum_of_nonneg (fun t _ =>
    Finset.sum_nonneg fun c _ => integral_nonneg fun u => by
      dsimp [packet9ScalarMarkedRowWeight]
      positivity)]
  apply Finset.sum_congr rfl
  intro t ht
  rw [ENNReal.ofReal_sum_of_nonneg (fun c _ => integral_nonneg fun u => by
    dsimp [packet9ScalarMarkedRowWeight]
    positivity)]
  apply Finset.sum_congr rfl
  intro c hc
  exact packet9ScalarMarkedRowWeight_integral_eq G κ s B t c hB

/-- A scalar group's rowwise real weighted integrals obey its extended-real mass budget. -/
theorem packet9ScalarGroups_weightedMass_le {X : Type} [MeasurableSpace X] [AddZeroClass X]
    (G : Packet9ScalarGroups 1 X) (κ s B : ℝ)
    (hB0 : 0 ≤ B) (hB : G.mass κ s ≤ ENNReal.ofReal B) :
    (∑ t, ∑ c, ∫ u, packet9ScalarMarkedRowWeight G κ s t c u
      ∂(G.row t c).base) ≤ B := by
  have hEq := packet9ScalarGroups_weightedMass_eq G κ s B hB
  have hnonneg : 0 ≤ ∑ t, ∑ c, ∫ u, packet9ScalarMarkedRowWeight G κ s t c u
      ∂(G.row t c).base := by
    apply Finset.sum_nonneg
    intro t ht
    apply Finset.sum_nonneg
    intro c hc
    exact integral_nonneg fun u => by dsimp [packet9ScalarMarkedRowWeight]; positivity
  have hreal : ENNReal.ofReal (∑ t, ∑ c,
      ∫ u, packet9ScalarMarkedRowWeight G κ s t c u ∂(G.row t c).base) ≤
        ENNReal.ofReal B := hEq ▸ hB
  exact (ENNReal.ofReal_le_ofReal_iff hB0).mp hreal

/-- The lattice rows present in the scalar marked group. -/
abbrev Packet9ScalarLatticeRowIndex (G : Packet9ScalarGroups 1 Z) :=
  Fin G.count × (Fin 2 → Fin 3)

/-- The plane rows present in the scalar marked group. -/
abbrev Packet9ScalarPlaneRowIndex (G : Packet9ScalarGroups 1 P) :=
  Fin G.count × (Fin 2 → Fin 3)

/-- Indices for both carriers, kept disjoint so each marked term retains its own measure. -/
abbrev Packet9ScalarMarkedRowIndex (L : Packet9ScalarGroups 1 Z)
    (V : Packet9ScalarGroups 1 P) :=
  Packet9ScalarLatticeRowIndex L ⊕ Packet9ScalarPlaneRowIndex V

/-- One lattice row flattened from its single relative coordinate. -/
def packet9ScalarMarkedLatticeKernel (L : Packet9ScalarGroups 1 Z)
    (V : Packet9ScalarGroups 1 P) : Packet9ScalarMarkedRowIndex L V → Z → ℂ
  | .inl (t, c) => fun x => (L.row t c).density (fun _ => x)
  | .inr _ => 0

/-- The plane row measure pushed from the one-relative-coordinate carrier. -/
noncomputable def packet9ScalarMarkedPlaneMeasure (L : Packet9ScalarGroups 1 Z)
    (V : Packet9ScalarGroups 1 P) : Packet9ScalarMarkedRowIndex L V → Measure P
  | .inl _ => 0
  | .inr (t, c) => (V.row t c).base.map (packet9ScalarFinOneEquiv P)

/-- One plane row flattened from its single relative coordinate. -/
def packet9ScalarMarkedPlaneKernel (L : Packet9ScalarGroups 1 Z)
    (V : Packet9ScalarGroups 1 P) : Packet9ScalarMarkedRowIndex L V → P → ℂ
  | .inl _ => 0
  | .inr (t, c) => fun x =>
      (V.row t c).density ((packet9ScalarFinOneEquiv P).symm x)

/-- The Fourier multiplier of the lattice and plane marked rows at the same shell. -/
noncomputable def packet9ScalarMarkedGroupsMultiplier
    (L : Packet9ScalarGroups 1 Z) (V : Packet9ScalarGroups 1 P) (p : P) : ℂ :=
  packet9ScalarMarkedRowMultiplier
    (packet9ScalarMarkedLatticeKernel L V)
    (packet9ScalarMarkedPlaneMeasure L V)
    (packet9ScalarMarkedPlaneKernel L V) p

/-- The lattice Fourier mass integral is the row integral on its one-offset carrier. -/
theorem packet9ScalarMarkedLatticeWeightedIntegral_eq
    (L : Packet9ScalarGroups 1 Z) (κ s : ℝ)
    (hposL : L.position = packet9ScalarLatticePosition)
    (hbaseL : ∀ t c, (L.row t c).base = Measure.count)
    (t : Fin L.count) (c : Fin 2 → Fin 3) :
    (∫ x, packet8ConnectingWeight κ s (packet8LatticePosition x) *
      ‖(L.row t c).density (fun _ => x)‖ ∂Measure.count) =
      ∫ u, packet9ScalarMarkedRowWeight L κ s t c u ∂(L.row t c).base := by
  let e := packet9ScalarFinOneEquiv Z
  have hcount : (Measure.count : Measure (Fin 1 → Z)).map e = Measure.count :=
    packet9Scalar_count_map_equiv e
  rw [← hcount, integral_map_equiv e, hbaseL t c]
  congr 1
  funext u
  have hu : (fun _ : Fin 1 => e u) = u := by
    funext j
    have heval : e u = u 0 := rfl
    rw [heval]
    exact (congrArg u (Subsingleton.elim j 0)).symm
  have heval : e u = u 0 := rfl
  rw [hu, heval]
  simp [packet8ConnectingWeight, packet9ScalarMarkedRowWeight,
    packet9ScalarLatticePosition, packet8LatticePosition, hposL]

/-- The plane Fourier mass integral is the row integral on its one-offset carrier. -/
theorem packet9ScalarMarkedPlaneWeightedIntegral_eq
    (V : Packet9ScalarGroups 1 P) (κ s : ℝ)
    (hposV : V.position = id) (t : Fin V.count) (c : Fin 2 → Fin 3) :
    (∫ x, packet8ConnectingWeight κ s x *
      ‖(V.row t c).density ((packet9ScalarFinOneEquiv P).symm x)‖
      ∂((V.row t c).base.map (packet9ScalarFinOneEquiv P))) =
      ∫ u, packet9ScalarMarkedRowWeight V κ s t c u ∂(V.row t c).base := by
  rw [integral_map_equiv (packet9ScalarFinOneEquiv P)]
  congr 1
  funext u
  have he : (packet9ScalarFinOneEquiv P).symm
      ((packet9ScalarFinOneEquiv P) u) = u :=
    (packet9ScalarFinOneEquiv P).left_inv u
  have heval : (packet9ScalarFinOneEquiv P) u = u 0 := rfl
  rw [he, heval]
  simp [packet8ConnectingWeight, packet9ScalarMarkedRowWeight, hposV]

/-- The row masses of the scalar groups imply the multiplier estimate. The factor two
comes from bounding the lattice and plane budgets separately by their joint nonnegative budget. -/
theorem packet9ScalarMarkedGroups_multiplier_bounds
    (L : Packet9ScalarGroups 1 Z) (V : Packet9ScalarGroups 1 P)
    {κ s B : ℝ} (hκ : 0 < κ) (hs : 0 < s) (hB : 0 ≤ B)
    (hposL : L.position = packet9ScalarLatticePosition)
    (hposV : V.position = id)
    (hbaseL : ∀ t c, (L.row t c).base = Measure.count)
    (hmass : L.mass κ s + V.mass κ s ≤ ENNReal.ofReal B) :
    let K := max 1 (2 / κ ^ 2) * (2 * B)
    ‖packet9ScalarMarkedGroupsMultiplier L V 0‖ ≤ K ∧
      ∀ p : P, ‖packet9ScalarMarkedGroupsMultiplier L V p -
        packet9ScalarMarkedGroupsMultiplier L V 0‖ ≤
          (2 * K) * min 1 (‖p‖ / s) := by
  classical
  let BL : ℝ := B
  let hL : L.mass κ s ≤ ENNReal.ofReal BL := by
    have hv : 0 ≤ V.mass κ s := by simp [Packet9ScalarGroups.mass]
    exact (le_add_of_nonneg_right hv).trans (by simpa [BL] using hmass)
  let hV : V.mass κ s ≤ ENNReal.ofReal BL := by
    have hl : 0 ≤ L.mass κ s := by simp [Packet9ScalarGroups.mass]
    exact (le_add_of_nonneg_left hl).trans (by simpa [BL] using hmass)
  have hLreal := packet9ScalarGroups_weightedMass_le L κ s BL hB (by simpa [BL] using hL)
  have hVreal := packet9ScalarGroups_weightedMass_le V κ s BL hB (by simpa [BL] using hV)
  let I := Packet9ScalarMarkedRowIndex L V
  let Klat := packet9ScalarMarkedLatticeKernel L V
  let μplane := packet9ScalarMarkedPlaneMeasure L V
  let Cplane := packet9ScalarMarkedPlaneKernel L V
  have hC : ∀ i, AEStronglyMeasurable (Cplane i) (μplane i) := by
    intro i
    cases i with
    | inl i =>
      dsimp [Cplane, μplane, packet9ScalarMarkedPlaneKernel,
        packet9ScalarMarkedPlaneMeasure]
      fun_prop
    | inr i =>
      let R := V.row i.1 i.2
      have hm : Measurable (fun x : P => R.density
          ((packet9ScalarFinOneEquiv P).symm x)) :=
        R.measurable_density.comp (packet9ScalarFinOneEquiv P).symm.measurable
      change AEStronglyMeasurable (fun x : P => R.density
        ((packet9ScalarFinOneEquiv P).symm x)) ((R.base.map (packet9ScalarFinOneEquiv P)))
      exact hm.aestronglyMeasurable
  have hWL : ∀ i, Integrable
      (fun x => packet8ConnectingWeight κ s (packet8LatticePosition x) * ‖Klat i x‖)
      Measure.count := by
    intro i
    cases i with
    | inl i =>
      have hI := packet9ScalarMarkedRowWeight_integrable L κ s BL i.1 i.2
        (by simpa [BL] using hL)
      have hbase := hbaseL i.1 i.2
      rw [hbase] at hI
      let e := packet9ScalarFinOneEquiv Z
      have hcount : (Measure.count : Measure (Fin 1 → Z)).map e = Measure.count :=
        packet9Scalar_count_map_equiv e
      rw [← hcount, integrable_map_equiv e]
      have hfun : (fun x : Z => packet8ConnectingWeight κ s (packet8LatticePosition x) *
          ‖Klat (.inl i) x‖) ∘ e = packet9ScalarMarkedRowWeight L κ s i.1 i.2 := by
        funext u
        change packet8ConnectingWeight κ s (packet8LatticePosition (e u)) *
          ‖(L.row i.1 i.2).density (fun _ => e u)‖ =
            packet9ScalarMarkedRowWeight L κ s i.1 i.2 u
        have hu : (fun _ : Fin 1 => e u) = u := by
          funext j
          have heval : e u = u 0 := rfl
          rw [heval]
          exact (congrArg u (Subsingleton.elim j 0)).symm
        have heval : e u = u 0 := rfl
        rw [hu, heval]
        simp [Klat, packet9ScalarMarkedLatticeKernel,
          packet9ScalarMarkedRowWeight, packet9ScalarLatticePosition,
          packet8LatticePosition, packet8ConnectingWeight, hposL]
      exact hfun ▸ hI
    | inr i =>
      simp [Klat, packet9ScalarMarkedLatticeKernel]
  have hWC : ∀ i, Integrable
      (fun x => packet8ConnectingWeight κ s x * ‖Cplane i x‖) (μplane i) := by
    intro i
    cases i with
    | inl i =>
      dsimp [Cplane, μplane, packet9ScalarMarkedPlaneKernel,
        packet9ScalarMarkedPlaneMeasure]
      simp
    | inr i =>
      let R := V.row i.1 i.2
      have hI := packet9ScalarMarkedRowWeight_integrable V κ s BL i.1 i.2
        (by simpa [BL] using hV)
      let e := packet9ScalarFinOneEquiv P
      change Integrable (fun x : P => packet8ConnectingWeight κ s x *
        ‖R.density (e.symm x)‖) (R.base.map e)
      rw [integrable_map_equiv e]
      have hfun : (fun x : P => packet8ConnectingWeight κ s x *
          ‖R.density (e.symm x)‖) ∘ e = packet9ScalarMarkedRowWeight V κ s i.1 i.2 := by
        funext u
        change packet8ConnectingWeight κ s (e u) *
          ‖R.density (e.symm (e u))‖ =
            packet9ScalarMarkedRowWeight V κ s i.1 i.2 u
        have he : e.symm (e u) = u := e.left_inv u
        have heval : e u = u 0 := rfl
        rw [he, heval]
        simp [packet9ScalarMarkedRowWeight, packet8ConnectingWeight, R, hposV]
      exact hfun ▸ hI
  let rowMass : I → ℝ := fun i =>
    (∫ x, packet8ConnectingWeight κ s (packet8LatticePosition x) * ‖Klat i x‖
      ∂Measure.count) +
    ∫ x, packet8ConnectingWeight κ s x * ‖Cplane i x‖ ∂(μplane i)
  have hLterm (i : Packet9ScalarLatticeRowIndex L) :
      rowMass (.inl i) = ∫ u, packet9ScalarMarkedRowWeight L κ s i.1 i.2 u
        ∂(L.row i.1 i.2).base := by
    rcases i with ⟨t, c⟩
    simp only [rowMass, Klat, Cplane, μplane, packet9ScalarMarkedLatticeKernel,
      packet9ScalarMarkedPlaneKernel, packet9ScalarMarkedPlaneMeasure]
    simpa using packet9ScalarMarkedLatticeWeightedIntegral_eq L κ s hposL hbaseL t c
  have hVterm (i : Packet9ScalarPlaneRowIndex V) :
      rowMass (.inr i) = ∫ u, packet9ScalarMarkedRowWeight V κ s i.1 i.2 u
        ∂(V.row i.1 i.2).base := by
    rcases i with ⟨t, c⟩
    simp only [rowMass, Klat, Cplane, μplane, packet9ScalarMarkedLatticeKernel,
      packet9ScalarMarkedPlaneKernel, packet9ScalarMarkedPlaneMeasure]
    simpa using packet9ScalarMarkedPlaneWeightedIntegral_eq V κ s hposV t c
  have hLsum : (∑ i : Packet9ScalarLatticeRowIndex L, rowMass (.inl i)) =
      ∑ t, ∑ c, ∫ u, packet9ScalarMarkedRowWeight L κ s t c u
        ∂(L.row t c).base := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro c hc
    exact hLterm (t, c)
  have hVsum : (∑ i : Packet9ScalarPlaneRowIndex V, rowMass (.inr i)) =
      ∑ t, ∑ c, ∫ u, packet9ScalarMarkedRowWeight V κ s t c u
        ∂(V.row t c).base := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro c hc
    exact hVterm (t, c)
  have hMass : (∑ i, rowMass i) ≤ 2 * B := by
    rw [Fintype.sum_sum_type, hLsum, hVsum]
    simpa [two_mul] using add_le_add hLreal hVreal
  have hresult := packet9ScalarMarkedRowMultiplier_bounds_of_connectingWeight
    Klat μplane Cplane hκ hs hC hWL hWC hMass
  simpa [packet9ScalarMarkedGroupsMultiplier, Klat, μplane, Cplane] using hresult

/-- The scalar statement's `q = 0` budget gives the order-two marked comparison with the source decay
`C · 2^(-j/128)`. The prefactor depends only on the reserved weight parameter `κ`. -/
theorem packet9ScalarMarkedGroups_decayComparison
    (L : Packet9ScalarGroups 1 Z) (V : Packet9ScalarGroups 1 P)
    {κ s : ℝ} (C : ℝ≥0) (j : ℕ)
    (hκ : 0 < κ) (hs : 0 < s)
    (hposL : L.position = packet9ScalarLatticePosition)
    (hposV : V.position = id)
    (hbaseL : ∀ t c, (L.row t c).base = Measure.count)
    (hbudget : L.mass κ s + V.mass κ s ≤
      ENNReal.ofReal ((C : ℝ) * (2 : ℝ) ^ (-(j : ℝ) / 128))) :
    let C' := 2 * max 1 (2 / κ ^ 2) * (C : ℝ)
    ‖packet9ScalarMarkedGroupsMultiplier L V 0‖ ≤
        C' * (2 : ℝ) ^ (-(j : ℝ) / 128) ∧
      ∀ p : P, ‖packet9ScalarMarkedGroupsMultiplier L V p -
        packet9ScalarMarkedGroupsMultiplier L V 0‖ ≤
          (2 * C') * (2 : ℝ) ^ (-(j : ℝ) / 128) * min 1 (‖p‖ / s) := by
  have hB : 0 ≤ (C : ℝ) * (2 : ℝ) ^ (-(j : ℝ) / 128) := by positivity
  have hresult := packet9ScalarMarkedGroups_multiplier_bounds L V hκ hs hB
    hposL hposV hbaseL hbudget
  simpa [mul_assoc, mul_left_comm, mul_comm] using hresult

/-- The order-two consequence of the scalar statement. This uses only its `q = 0` weighted
row-mass clause; the profile testing identity remains available for the proof. -/
theorem packet9ScalarMarkedAt_orderTwoMultiplierComparison
    {F : Family} {β x y : ℝ}
    {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    {w : LiquidHoneycombWeights} {d C₇ : ℝ} {ν : StationaryErgodicLozengeLaw}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (M : Packet8NativeSelectedMemberAt ν T)
    {ι : Type*} {N : ι → AdaptedInfraredCutoffData}
    (H : Packet7C3NativeCouplingSelection N) (i : ι) (hi : N i = T.native)
    (hf : ∀ u : ℝ, |u| < H.choose → ∀ j,
      0 < (packet7C3Field T.native u j).re)
    (Md : Packet8NativeSelectedDensityAt M (packet7C3ReferenceDensityHistory T.native
      (packet9ScalarInverse H i) H.choose H.choose_spec.choose_spec.choose_spec.1 hf) C₇)
    (hcard : Packet9ScalarMarkedAt T M H i hi hf Md) :
    ∃ κ r, 0 < κ ∧ Packet9BandRadius T.native r ∧
      ∃ (L : ∀ q : ℕ, ℕ → Packet9ScalarGroups (q + 1) Z)
        (V : ∀ q : ℕ, ℕ → Packet9ScalarGroups (q + 1) P) (C : ℝ≥0),
        ∀ j, let s := infraredScale T.native.shell j
          let l := L 0 j
          let v := V 0 j
          l.position = packet9ScalarLatticePosition ∧ v.position = id ∧
          (∀ t c, (l.row t c).base = Measure.count) ∧
          let C₂ := 2 * max 1 (2 / κ ^ 2) * (C : ℝ)
          ‖packet9ScalarMarkedGroupsMultiplier l v 0‖ ≤
              C₂ * (2 : ℝ) ^ (-(j : ℝ) / 128) ∧
            ∀ p : P, ‖packet9ScalarMarkedGroupsMultiplier l v p -
              packet9ScalarMarkedGroupsMultiplier l v 0‖ ≤
                (2 * C₂) * (2 : ℝ) ^ (-(j : ℝ) / 128) * min 1 (‖p‖ / s) := by
  rcases hcard with ⟨_, _, κ, r, hκ, hband, L, V, hrows⟩
  obtain ⟨C, hC⟩ := hrows 0
  refine ⟨κ, r, hκ, hband, L, V, C, ?_⟩
  intro j
  let s := infraredScale T.native.shell j
  let l := L 0 j
  let v := V 0 j
  rcases hC j with ⟨hposL, hposV, hbaseL, hbudget, _⟩
  have hs : 0 < s := by
    dsimp [s]
    exact div_pos T.native.shell.dStar.property (by positivity)
  have hbudget' : l.mass κ s + v.mass κ s ≤
      ENNReal.ofReal ((C : ℝ) * (2 : ℝ) ^ (-(j : ℝ) / 128)) := by
    simpa [s, l, v] using hbudget
  have hbound := packet9ScalarMarkedGroups_decayComparison
    l v C j hκ hs hposL hposV hbaseL hbudget'
  refine ⟨hposL, hposV, hbaseL, ?_⟩
  simpa [s, l, v] using hbound

end TiltedIsing.Impl.RG.Weak51

end
