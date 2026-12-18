-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFColorMultilinear
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFInputTransport
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOutputTransport
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBulkJetCorrection
import Mathlib.Tactic

/-! # Degree-uniform canonical quotient shell response -/

@[expose] public section
open Classical
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The finite degree-vector sum is multilinear in the inputs of the
same concrete chart used in the signed norm estimate. -/
noncomputable def finiteVolumeBBFColorChartSumMultilinear
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) {r : ℕ}
    (d : Fin (r + 1) → ℕ) :
    MultilinearMap ℂ (fun _ : Fin (r + 1) => FiniteVolumeJetChart Γ) (FiniteVolumeJetChart Γ) :=
  ∑ i : Σ (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range (d i + 2 + 1))})
      (S : JetKernelOneStepSelections (fun i => d i + 2) e.val),
      JetKernelOneStepColorFiber d e.val S,
    (jetKernelOneStepDatumOfFiber (by omega) d i.1.val i.2.1 i.2.2).quotientChartMultilinear
      Γ twist κ ρ s cΓ hρ hs ζ g

theorem finiteVolumeBBFColorChartSumMultilinear_apply
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) {r : ℕ}
    (d : Fin (r + 1) → ℕ) (u : Fin (r + 1) → FiniteVolumeJetChart Γ) :
    finiteVolumeBBFColorChartSumMultilinear Γ twist κ ρ s cΓ hρ hs ζ g d u =
      finiteVolumeBBFColorChartSum Γ twist κ ρ s cΓ hρ hs ζ g d u := by
  simp only [finiteVolumeBBFColorChartSumMultilinear, MultilinearMap.sum_apply,
    JetKernelOneStepColorDatum.quotientChartMultilinear_apply, finiteVolumeBBFColorChartSum,
    finiteVolumeBBFCanonicalChart]

/-- The complete branching chart over input degrees is absolutely
summable with the same homogeneous envelope. -/
theorem finiteVolumeBBFColorChartSum_envelope
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ) (htwist : ∀ w z, ‖twist w z‖ = 1)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (U V : JetLeg × Q[Γ] → H) (hg : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
    (hU : ∀ l, ‖U l‖ ≤ 1) (hV : ∀ m, ‖V m‖ ≤ 1)
    (κ ρ s cΓ lam : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (hlam : 0 ≤ lam)
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ lam / s ^ 2)
    (ζ : ℂ) (hζ : ζ ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    {r : ℕ} (hr : 1 ≤ r) (u : Fin (r + 1) → FiniteVolumeJetChart Γ) :
    let B := fun d => finiteVolumeBBFColorChartSum Γ twist κ ρ s cΓ hρ hs ζ g d u
    Summable B ∧ ‖∑' d, B d‖ ≤ (4 / ((r + 1 : ℕ) * (r : ℝ)) *
      lam ^ r * (1 / 2 : ℝ) ^ (r + 1)) * ∏ i, ‖u i‖ := by
  intro B
  let M (d : Fin (r + 1) → ℕ) : ℝ :=
    ∑ e : {e // e ∈ Fintype.piFinset (fun i => Finset.range (d i + 2 + 1))},
      ∑ S : JetKernelOneStepSelections (fun i => d i + 2) e.val,
      ∑ b : JetKernelOneStepColorFiber d e.val S,
        ‖(jetKernelOneStepDatumOfFiber (by omega) d e.val S b).quotientChart
          Γ twist κ ρ s cΓ hρ hs ζ g u‖
  have hc (d : Fin (r + 1) → ℕ) :=
    finiteVolumeBBFColorChartSum_counted Γ twist htwist g ht U V hg hU hV
      κ ρ s cΓ lam hκ hρ hs hcΓ hlam hgl ζ hζ d u
  let a := 1 / Real.sqrt (2 * ‖ζ‖)
  let τ := Real.sqrt cΓ / ρ
  let C : ℝ := 4 / ((r + 1 : ℕ) * (r : ℝ)) * lam ^ r * (1 / 2 : ℝ) ^ (r + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hdegree (d : Fin (r + 1) → ℕ) :
      jetKernelOneStepCountedBranching (fun i => d i + 2) a τ lam ≤ C := by
    have hd := jetKernelOneStep_counted_branching_reserve (fun i => d i + 2)
      (by omega) a τ lam (by dsimp [a]; positivity) (by dsimp [τ]; positivity) hlam hreserve
    simpa only [jetKernelOneStepCountedBranching, C, Nat.add_sub_cancel] using hd
  let mass := fun i : Fin (r + 1) => finiteVolumeJetChartDegreeMass Γ (u i)
  let productMass := fun d : Fin (r + 1) → ℕ => ∏ i, mass i (d i)
  have hf : Summable productMass ∧ (∑' d, productMass d) ≤ ∏ i, ‖u i‖ :=
    jetKernelOneStep_dependent_product_rows mass
      (fun i => ‖u i‖) (fun i => finiteVolumeJetChartDegreeMass_nonneg Γ (u i))
      (fun i => (finiteVolumeJetChartDegreeMass_tsum Γ (u i)).1)
      (fun i => (finiteVolumeJetChartDegreeMass_tsum Γ (u i)).2.le)
  have hh := finiteVolumeBBFCanonicalChart_sum_le_of_majorant B M (fun d => C * productMass d)
    (fun d => (hc d).1) (fun d => (hc d).2.trans (mul_le_mul_of_nonneg_right (hdegree d)
      (Finset.prod_nonneg (fun i _ => finiteVolumeJetChartDegreeMass_nonneg Γ (u i) (d i)))))
    (hf.1.mul_left C)
  refine ⟨hh.2.1, (hh.2.2.1.trans hh.2.2.2).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hf.2 hC

/-- The degree-uniform chart envelope on the actual shifted-grid shell.
The Gram and weighted-line hypotheses are supplied by the same shell
bounds used in the bulk analytic estimate. -/
theorem sourceRGShellBounds_quotient_branching_envelope
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (P : InfraredTorusPeriodBasis Γ) (B b N cstar : ℝ)
    (hB : 0 ≤ B) (hb : 0 < b) (hN : 0 < N) (hc : 0 < cstar)
    (hupper : ∀ x, momentumNorm (P.linear x) ≤ B * N * momentumNorm x)
    (hlower : ∀ x, b * N * momentumNorm x ≤ momentumNorm (P.linear x))
    (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ) (htwist : ∀ w x, ‖twist w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ ρ : ℝ) (hρ : 0 < ρ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hstop : cstar ≤ N * infraredScale D.shell k)
    (ζ : ℂ) (hζ : ζ ≠ 0) {r : ℕ} (hr : 1 ≤ r)
    (u : Fin (r + 1) → FiniteVolumeJetChart Γ) :
    let s := infraredScale D.shell k
    let L := max 1 ‖jetAdaptedMomentumInverse D‖
    let C := (4 / b ^ 2) * (2 * B / Real.pi + cstar⁻¹) ^ 2 * L ^ 2 * c₁
    let c := C * s * (2 * L) ^ 4
    let lam := c₁ * s / c
    ∀ hs : 0 < s, 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (c / s) / ρ) ≤ 1 →
    let row := fun d => finiteVolumeBBFColorChartSum Γ twist κ ρ s (c / s) hρ hs ζ
      (finiteVolumeJetBBFUnitPairing Γ twist g s c) d u
    Summable row ∧ ‖∑' d, row d‖ ≤ (4 / ((r + 1 : ℕ) * (r : ℝ)) *
      lam ^ r * (1 / 2 : ℝ) ^ (r + 1)) * ∏ i, ‖u i‖ := by
  intro s L C c lam hs hreserve
  obtain ⟨S⟩ := hg.1.2
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have hC : 0 < C := by
    have := S.line_pos
    dsimp only [C]
    positivity
  have hc' : 0 < c := by dsimp only [c]; positivity
  have hlam : 0 ≤ lam := by
    have := S.line_pos
    dsimp only [lam]
    positivity
  obtain ⟨ht, hline, U, V, hgram, hU, hV⟩ :=
    sourceRGShellBounds_quotient_BBF Γ P B b N cstar hB hb hN hc hupper hlower
      twist htwist D k κ c₁ cΓ g hm hg hstop
  exact finiteVolumeBBFColorChartSum_envelope Γ twist htwist
    (finiteVolumeJetBBFUnitPairing Γ twist g s c) ht U V hgram hU hV κ ρ s (c / s)
    lam S.kappa_nonneg hρ hs (div_pos hc' hs) hlam hline ζ hζ hreserve hr u

end TiltedIsing.Impl.RG
