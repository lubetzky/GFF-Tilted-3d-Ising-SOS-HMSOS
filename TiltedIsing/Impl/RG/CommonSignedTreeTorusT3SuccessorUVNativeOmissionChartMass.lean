-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionExceptionalMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionNativeEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSectionWindowLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSameTreePin
import Mathlib.Tactic

/-! # The omitted native histories split into long and exceptional rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51 Filter
open scoped ENNReal Topology
open TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "𝓕" => (SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex)))

/-- If an endpoint of a native history is omitted from the kept section, its consumer length is
undefined or reaches the quarter-systole long window. This is the geometric classification used
before taking the signed sum. -/
theorem uvSectionOmittedHistory_long_or_exceptional
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} {k d : ℕ} (hT : T ∈ D.tori) (root : HexCoord) (patch : Finset HexVertex)
    (hpatch : uvSectionBall T root ⊆ patch) (σ : Equiv.Perm (Fin d))
    (h : UVNativeFieldHistory T k) (e : d = physicalT3OuterEmittedDegree h.val) (hd : 0 < d)
    (i : Fin (k+1)) (hOutside : h.val.1 i ∉ uvSectionEndpoints D T root patch) :
    (uvSectionFieldLength D hT root σ h).isNone ∨
      (uvSectionFieldLength D hT root σ h).any
        (fun L => decide (vacuumTreeSystole T / 4 ≤ L)) = true := by
  classical
  cases hlen : uvSectionFieldLength D hT root σ h with
  | none => exact Or.inl (by simp)
  | some L =>
    right
    simp only [Option.any_some]
    by_contra hn
    have hLt : L < vacuumTreeSystole T / 4 := lt_of_not_ge (by simpa using hn)
    have hmem := uvSectionFieldLength_endpoint_mem_of_lt D hT root patch hpatch σ h e hd hlen hLt i
    exact hOutside hmem

/-- On a finite native history window, every omitted row is assigned exactly once to its long or
`none`-length part. This preserves the original row and signs before any norm estimate. -/
theorem uvSectionOmitted_sum_eq_long_add_exceptional
    {A : Type*} (F : Finset A) (len : A → Option ℝ) (R : ℝ) (omitted : A → Prop)
    (row : A → ℂ)
    (hCover : ∀ a ∈ F, omitted a →
      len a = none ∨ (len a).any (fun L => decide (R ≤ L)) = true) :
    (∑ a ∈ F, if omitted a then row a else 0) =
      (∑ a ∈ F, if omitted a ∧ (len a).any (fun L => decide (R ≤ L)) = true
        then row a else 0) +
      (∑ a ∈ F, if omitted a ∧ len a = none then row a else 0) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases ho : omitted a
  · cases hlen : len a with
    | none => simp [ho]
    | some L =>
      have hnone : len a ≠ none := by rw [hlen]; simp
      have hlong := (hCover a ha ho).resolve_left hnone
      have hlong' : decide (R ≤ L) = true := by simpa [hlen] using hlong
      have hle : R ≤ L := of_decide_eq_true hlong'
      simp [ho, hle]
  · simp [ho]

/-- A pointwise split of omitted rows into long and exceptional pieces gives the additive chart
bound with exactly the `finiteVolumeJetChartWeight` used by S-8. `hSplit` is discharged by
`uvSectionOmittedHistory_long_or_exceptional` after expanding the signed history sums. -/
theorem uvSectionOmitted_chartMass_tsum_le_of_components
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (hτ : ∀ w x, ‖G.flavorTwist D w x‖ = 1)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (omitted long exceptional : (n : ℕ) → Fin (n+2) →
      (Fin (n+2) → JetLeg × Q[T]) → ℂ)
    (hSplit : ∀ n i z, ‖omitted n i z‖ ≤ ‖long n i z‖ + ‖exceptional n i z‖)
    (BLong BExceptional : ℕ → ℝ)
    (hLong : ∀ n i, (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
      uvChartWordWeight Γ[T] κ s z * ‖long n i z‖ else 0) ≤ BLong n)
    (hExceptional : ∀ n i, (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
      uvChartWordWeight Γ[T] κ s z * ‖exceptional n i z‖ else 0) ≤ BExceptional n) :
    (∑' n : ℕ, ENNReal.ofReal
      (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Q[T],
        finiteVolumeJetChartWeight Γ[T] κ ρ s ⟨n, α, q⟩ *
          ‖(∑ σ : Equiv.Perm (Fin (n+2)), (σ.sign : ℂ) *
              omitted n (σ.symm 0)
                ((fun i => (α i, (Fin.cons 0 q : Fin (n+2) → Q[T]) i)) ∘ σ)) /
            ∏ j : Fin (n+1), finiteVolumeBBFLegGauge Γ[T]
              (G.flavorTwist D) (α j.succ).1 (q j)‖)) ≤
      ∑' n : ℕ, ENNReal.ofReal
        (ρ ^ (n+2) * s ^ (((n+2 : ℕ) : ℝ) / 2 - 2) * (BLong n + BExceptional n)) := by
  refine ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal ?_
  have hB : ∀ i : Fin (n+2),
      (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
        uvChartWordWeight Γ[T] κ s z * ‖omitted n i z‖ else 0) ≤ BLong n + BExceptional n := by
    intro i
    calc
      _ ≤ (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
            uvChartWordWeight Γ[T] κ s z * (‖long n i z‖ + ‖exceptional n i z‖) else 0) := by
        refine Finset.sum_le_sum fun z _ => ?_
        split_ifs with hp
        · exact mul_le_mul_of_nonneg_left (hSplit n i z) (uvChartWordWeight_nonneg _ hs.le z)
        · exact le_rfl
      _ = _ := by
        calc
          _ = (∑ z : Fin (n+2) → JetLeg × Q[T],
                ((if (z i).2 = 0 then uvChartWordWeight Γ[T] κ s z * ‖long n i z‖ else 0) +
                  (if (z i).2 = 0 then uvChartWordWeight Γ[T] κ s z * ‖exceptional n i z‖ else 0))) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              by_cases hz : (z i).2 = 0 <;> simp [hz, mul_add]
          _ = _ := by rw [Finset.sum_add_distrib]
      _ ≤ _ := add_le_add (hLong n i) (hExceptional n i)
  exact uvSlottedAlt_chartMass_le G D hτ κ ρ s hρ hs n (omitted n) hB

/-- Add the long-native and exceptional S-8 inputs. The eventual row identity is supplied by the
quarter-systole classification above together with the signed-window readback. -/
theorem uvSectionNativeOmission_S8Mass_of_components
    {Γ : AddSubgroup Pt} (κ ρ scale period δ rate : ℝ) (hρ : 0 < ρ) (hscale : 0 < scale)
    {CLong CExceptional : ℝ}
    (long exceptional omitted : (ℕ × Finset HexVertex) → ℕ → FiniteVolumeJetIndex Γ → ℂ)
    (hLong : PhysicalT3UVSectionS8Mass Γ κ ρ scale period CLong rate δ long)
    (hExceptional : PhysicalT3UVSectionS8Mass Γ κ ρ scale period CExceptional rate δ exceptional)
    (hSplit : ∀ᶠ t in 𝓕, ∀ k j, omitted t k j = long t k j + exceptional t k j) :
    PhysicalT3UVSectionS8Mass Γ κ ρ scale period (CLong + CExceptional) rate δ omitted := by
  intro I
  filter_upwards [hLong I, hExceptional I, hSplit] with t hL hE hS
  calc
    (∑ p ∈ I, finiteVolumeJetChartWeight Γ κ ρ scale p.2 * ‖omitted t p.1 p.2‖) ≤
        ∑ p ∈ I, finiteVolumeJetChartWeight Γ κ ρ scale p.2 *
          (‖long t p.1 p.2‖ + ‖exceptional t p.1 p.2‖) := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [hS p.1 p.2]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (finiteVolumeJetChartWeight_pos Γ κ ρ scale hρ hscale p.2).le
    _ = (∑ p ∈ I, finiteVolumeJetChartWeight Γ κ ρ scale p.2 * ‖long t p.1 p.2‖) +
        ∑ p ∈ I, finiteVolumeJetChartWeight Γ κ ρ scale p.2 * ‖exceptional t p.1 p.2‖ := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
    _ ≤ CLong * δ * Real.exp (-rate * Real.sqrt (period * scale)) +
        CExceptional * δ * Real.exp (-rate * Real.sqrt (period * scale)) := add_le_add hL hE
    _ = (CLong + CExceptional) * δ * Real.exp (-rate * Real.sqrt (period * scale)) := by ring

/-- The first-site pin is linear, so an eventual raw-word split induces the matching S-8 split
after `uvFieldPinAlternating`. This is the interface for the native omission term. -/
theorem uvFieldPinAlternating_add
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData)
    (A B : (d : ℕ) → (Fin d → JetLeg) → (Fin d → Q[T]) → ℂ)
    (j : FiniteVolumeJetIndex Γ[T]) :
    uvFieldPinAlternating G D (fun d α x => A d α x + B d α x) j =
      uvFieldPinAlternating G D A j + uvFieldPinAlternating G D B j := by
  have h := uvFieldPinAlternating_sub G D
    (fun d α x => A d α x + B d α x) B j
  have hfun : (fun d α x => A d α x + B d α x - B d α x) = A := by
    funext d α x
    simp
  rw [hfun] at h
  exact sub_eq_iff_eq_add.mp h

/-- S-8 mass for the omitted rows after applying the native first-site pin. The raw split is the
finite-history long/exceptional decomposition; the pin remains on the original ordered word. -/
theorem uvSectionNativeOmission_pinnedS8Mass_of_components
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (κ ρ scale period δ rate : ℝ)
    (hρ : 0 < ρ) (hscale : 0 < scale) {CLong CExceptional : ℝ}
    (long exceptional omitted : (ℕ × Finset HexVertex) → ℕ →
      (d : ℕ) → (Fin d → JetLeg) → (Fin d → Q[T]) → ℂ)
    (hLong : PhysicalT3UVSectionS8Mass Γ[T] κ ρ scale period CLong rate δ
      (fun t k j => uvFieldPinAlternating G D (long t k) j))
    (hExceptional : PhysicalT3UVSectionS8Mass Γ[T] κ ρ scale period CExceptional rate δ
      (fun t k j => uvFieldPinAlternating G D (exceptional t k) j))
    (hSplit : ∀ᶠ t in 𝓕, ∀ k d α x,
      omitted t k d α x = long t k d α x + exceptional t k d α x) :
    PhysicalT3UVSectionS8Mass Γ[T] κ ρ scale period (CLong + CExceptional) rate δ
      (fun t k j => uvFieldPinAlternating G D (omitted t k) j) := by
  apply uvSectionNativeOmission_S8Mass_of_components κ ρ scale period δ rate hρ hscale
    (fun t k j => uvFieldPinAlternating G D (long t k) j)
    (fun t k j => uvFieldPinAlternating G D (exceptional t k) j)
    (fun t k j => uvFieldPinAlternating G D (omitted t k) j) hLong hExceptional ?_
  filter_upwards [hSplit] with t ht
  intro k j
  have hraw : omitted t k = fun d α x => long t k d α x + exceptional t k d α x := by
    funext d α x
    exact ht k d α x
  exact (congrArg (fun c => uvFieldPinAlternating G D c j) hraw).trans
    (uvFieldPinAlternating_add G D (long t k) (exceptional t k) j)

end TiltedIsing.Impl.RG.Packet3
