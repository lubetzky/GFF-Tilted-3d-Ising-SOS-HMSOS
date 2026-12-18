-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBulkAnchoredTails
import Mathlib.Tactic

/-! # Dominated convergence in the rooted quotient spatial norm -/

public section
open Classical Filter
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- Rooted weighted convergence after a finite common output chart.
The error includes the aligned difference and the absolute discarded
mass on each carrier. The latter makes the formulation independent of
the representatives used outside the common chart (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
@[expose] def TorusFirstTreesAnchoredBulkLimitAt
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (cut : TorusFirstStepCutoff) (c a ρ₀ : ℝ) (z : HexCoord := 0) : Prop :=
  ∀ (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ A.tori),
    Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop →
    ∀ (F : Finset TorusFirstTreesPlanarSourceEdge) (ρ : ℝ), 0 ≤ ρ → ρ ≤ ρ₀ →
    ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (b : Bool)
      (ε : ℝ), 0 < ε →
    ∃ d : ℕ, ∀ᶠ n : ℕ in atTop,
      let Γ := rgPeriodLattice (T n).basis
      let p := torusFirstTreesBulkOutput (firstTreeWindowSite sites d)
      let W := firstTreeWindowSupport sites d
      let I := W.powerset.filter fun S => torusFirstTreesBulkOccurrence (z,b) ∈ S
      let U := firstTreeWindowLabels sites d
      ∃ e, ∃ (out : Fin (2*e) ≃ QuotientHexVertex Γ) (f : Fin (2*d) ↪o Fin (2*e)),
        (out : Fin (2*e) → _) ∘ f = quotientHex Γ ∘ p ∧
        ∀ (y : TorusFirstTreesBulkParameters F ρ),
          let source := torusFirstTreesProjectedSource (T n) F y.2.val
          let planar := torusFirstTreesBulkPlanarEffective A β ξ cut L M F y.2.val c sites
          let torus := torusFirstTreesBulkTorusEffective A β ξ (hT n) cut y.1.val c source out
          (∑ S ∈ I, ENNReal.ofReal
            (‖torusFirstTreesBulkPhase y.1.val p (U S) * torus ((U S).image f) - planar S‖ *
              Real.exp (a*anchoredTreeLength S))) +
            torusFirstTreesBulkOutputMass A β ξ (hT n) cut y.1.val c a source out
              (torusFirstTreesBulkOutside out W b z) +
            (∑' S : TorusFirstTreesBulkPlanarOutside W b z,
              ENNReal.ofReal (‖planar S.val‖ * Real.exp (a*anchoredTreeLength S.val))) <
            ENNReal.ofReal ε

private theorem small_exponential (m : ℝ) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε)
    (B : ℝ≥0∞) (hB : B ≠ ⊤) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ENNReal.ofReal (Real.exp (-m*Q)) * B ≤ ENNReal.ofReal ε := by
  have he : Tendsto (fun q : ℝ => Real.exp (-m*q)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hm))
  have hh := (he.mul_const B.toReal).eventually_lt_const (show (0:ℝ)*B.toReal < ε by simpa)
  obtain ⟨q,hq,hqε⟩ := ((eventually_ge_atTop (0:ℝ)).and hh).exists
  refine ⟨q,hq,?_⟩
  rw [← ENNReal.ofReal_toReal hB,← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hqε.le

/-- The exact fixed-output convergence and the reserved rooted torus
mass yield uniform convergence in every strictly smaller spatial norm. -/
theorem torusFirstTrees_anchoredBulkLimit_of_reserve
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (cut : TorusFirstStepCutoff) (c a s η ρ₀ : ℝ)
    (ha : 0 ≤ a) (hmargin : 0 < s/2-a) (hη : 0 ≤ η)
    {z : HexCoord} (hfixed : TorusFirstTreesBulkFixedOutputAt A β ξ cut c ρ₀ z)
    (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hlargeReserve : ∃ N : ℕ, ∀ (T : RGTorusShape) (hT : T ∈ A.tori), N ≤ T.scale →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (ρ : ℝ), 0 ≤ ρ → ρ ≤ ρ₀ →
      ∀ e (out : Fin (2*e) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
      let base (p : TorusFirstTreesInput T Finset.univ) :=
        torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
          torusFirstTreesInputBaseScalar A β ξ hT cut.cutoff.weights y p
      ∀ root, torusFirstTreesFullFootprintRootedMass cut y c s η ρ out base root ≤ B) :
    TorusFirstTreesAnchoredBulkLimitAt A β ξ cut c a ρ₀ z := by
  intro T hT hscale F ρ hρ hρmax L M sites b ε hε
  let q := ε/4
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨Q,hQ,hQB⟩ := small_exponential (s/2-a) hmargin q hq B hB
  obtain ⟨d,_,hball⟩ := torusFirstTrees_bulkOutputBall sites (z,b) Q hQ
  let W := firstTreeWindowSupport sites d
  let I := W.powerset.filter fun S => torusFirstTreesBulkOccurrence (z,b) ∈ S
  let p := torusFirstTreesBulkOutput (firstTreeWindowSite sites d)
  let C := ENNReal.ofReal q
  have hI (S : Finset FieldOccurrence) (hS : S ∈ I) :
      S ⊆ W ∧ torusFirstTreesBulkOccurrence (z,b) ∈ S :=
    ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1,(Finset.mem_filter.mp hS).2⟩
  obtain ⟨N,hN⟩ := hlargeReserve
  have hsize : ∀ᶠ n : ℕ in atTop, (N : ℝ) ≤ ((T n).scale : ℝ) :=
    tendsto_atTop.mp hscale _
  have hchart := torusFirstTrees_bulkOutputChart_eventually A T hT hscale F p
    (torusFirstTrees_bulkOutput_window_inj sites d)
  have hTail : ∀ᶠ n : ℕ in atTop,
      let Γ := rgPeriodLattice (T n).basis
      ∀ (y : TorusFirstTreesBulkParameters F ρ) e (out : Fin (2*e) ≃ QuotientHexVertex Γ),
        torusFirstTreesBulkOutputMass A β ξ (hT n) cut y.1.val c a
            (torusFirstTreesProjectedSource (T n) F y.2.val) out
            (torusFirstTreesBulkOutside out W b z) ≤ C := by
    filter_upwards [hsize,hchart] with n hn hF
    intro Γ y e out
    let source := torusFirstTreesProjectedSource (T n) F y.2.val
    have hs := torusFirstTrees_projectedSource_norm_le (T n) F y.2.val ρ hρ y.2.property hF.1
    have hr := hN (T n) (hT n) (by exact_mod_cast hn) y.1.val y.1.property.1
      y.1.property.2.1 y.1.property.2.2 ρ hρ hρmax e out (quotientHex Γ (z,b))
    exact (torusFirstTrees_bulkOutsideMass_le A β ξ (hT n) cut y.1.val c a s η ρ Q
      ha hmargin.le hη hρ out W b source hs B hB (hball Γ) hr).trans hQB
  have hPlane := torusFirstTrees_bulkPlanarOutside_le A β ξ cut c a ρ₀ hfixed T hT hscale F
    ρ hρ hρmax L M sites W (firstTreeWindowSupport_physical sites d W Finset.Subset.rfl)
    b C hTail
  let w (S : Finset FieldOccurrence) := Real.exp (a*anchoredTreeLength S)
  let total := ∑ S ∈ I, w S
  have htotal : 0 ≤ total := Finset.sum_nonneg (fun _ _ => Real.exp_nonneg _)
  let τ := q/(1+total)
  have hτ : 0 < τ := div_pos hq (by linarith)
  have hcomp := torusFirstTrees_bulkFiniteChartLimit A β ξ cut c ρ₀ hfixed T hT hscale F ρ
    hρ hρmax L M sites d I b hI τ hτ
  refine ⟨d,?_⟩
  filter_upwards [hchart,hcomp,hTail] with n hchartn hcompn htailn
  intro Γ p' W' I' U
  obtain ⟨_,out,f,hf⟩ := hchartn
  refine ⟨_,out,f,hf,?_⟩
  intro y source planar torus
  have hclose : (∑ S ∈ I, ENNReal.ofReal
      (‖torusFirstTreesBulkPhase y.1.val p (U S) * torus ((U S).image f) - planar S‖ * w S)) ≤ C := by
    refine le_trans (Finset.sum_le_sum fun S hS => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ((hcompn _ out f hf S hS).2.2 y).le (Real.exp_nonneg _))) ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ => mul_nonneg hτ.le (Real.exp_nonneg _)),
      ← Finset.mul_sum]
    apply ENNReal.ofReal_le_ofReal
    change q/(1+total)*total ≤ q
    rw [div_mul_eq_mul_div,div_le_iff₀ (show 0 < 1+total by linarith)]
    nlinarith only [hq]
  refine (add_le_add (add_le_add hclose (htailn y _ out)) (hPlane y)).trans_lt ?_
  dsimp only [C]
  rw [← ENNReal.ofReal_add hq.le hq.le,← ENNReal.ofReal_add (add_nonneg hq.le hq.le) hq.le]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (by dsimp [q]; linarith)

end TiltedIsing.Impl.RG
