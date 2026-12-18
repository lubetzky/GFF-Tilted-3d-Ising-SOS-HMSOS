-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedChartMass
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedFixedOrder
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedInputMass
import Mathlib.Tactic

/-! # Selected winding charts with the common weighted lift envelope -/

public section
open Classical MeasureTheory
open scoped InnerProductSpace
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Convert the weighted determinant score on the full pinned lattice
words into the chart estimate. This conversion uses no shell hypotheses. -/
theorem finiteVolumeBBFWindingSelected_chart_norm_le_of_score
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (κ ρ s cGram : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hcGram : 0 < cGram)
    (ζ : ℂ) (hζ : ζ ≠ 0) {r q n : ℕ} (heven : Even (n + 2))
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 2)))
    (V : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (G : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (J : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ) (M : ℝ) :
    let X := FiniteVolumeBBFAnchoredLifts JetLeg (q + q) n
    let pr := fun l : JetLeg × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ]))
    let C (v : X) := jetKernelOneStepCovariance G (fun j => v.val (Fin.castAdd (n + 2) j))
    let Cq (v : X) := jetKernelOneStepCovariance (fun l m => J (pr l) (pr m))
      (fun j => v.val (Fin.castAdd (n + 2) j))
    let wt (v : X) := (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
      (fun i : Fin (n + 2) => (pr (v.val (Fin.natAdd (q + q) i))).2)
    let ω := (4 / 5 : ℝ) ^ (q + q + (n + 2))
    let Hist := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
    let I (h : Hist) (M : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
    let score (v : X) (h : Hist) := ω * wt v * ‖jetKernelOneStepInputProduct a V v.val *
      (contractionCovarianceProduct (C v) h.2.val * (I h (Cq v) - I h (C v)))‖
    Summable (fun v => ∑ h, score v h) →
    (∑' v, ∑ h, score v h) ≤ M →
    let F := finiteVolumeBBFWindingSelected Γ (q := q) a 0 V G J
    let α := (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
    let δ := (5 / 4 : ℝ) * (Real.sqrt cGram / ρ)
    ‖finiteVolumeBBFEncodeSelectedRow Γ τ κ ρ s cGram hρ hs ζ r q (by omega) F‖ ≤
      ((4 / ((r + 1).factorial : ℝ) * α ^ (n + 2) * δ ^ (2 * q)) /
        ∏ i, ((a.words i).length.factorial : ℝ)) * M := by
  intro X pr C Cq wt ω Hist I score hsum hmass F α δ
  let Fw (v : X) := finiteVolumeBBFLiftedWordDefect a V G J pr v.val
  let S (v : X) := wt v * ∑ h : Hist, ‖jetKernelOneStepInputProduct a V v.val *
    (contractionCovarianceProduct (C v) h.2.val * (I h (Cq v) - I h (C v)))‖
  have hω : 0 < ω := by dsimp only [ω]; positivity
  have hscore : (fun v : X => ω * S v) = (fun v => ∑ h, score v h) := by
    funext v
    rw [show ω * S v = (ω * wt v) * ∑ h : Hist, ‖jetKernelOneStepInputProduct a V v.val *
      (contractionCovarianceProduct (C v) h.2.val * (I h (Cq v) - I h (C v)))‖ from
        (mul_assoc _ _ _).symm, Finset.mul_sum]
  have hS : Summable S := (summable_mul_left_iff hω.ne').mp (hscore.symm ▸ hsum)
  have hpoint (v : X) : wt v * ‖Fw v‖ ≤ S v :=
    mul_le_mul_of_nonneg_left (finiteVolumeBBFWordDefectOfMatrices_norm_le a V v.val (Cq v) (C v))
      (by dsimp only [wt, finiteVolumeJetBBFPositionWeight]; positivity)
  have hSbound : (∑' v, S v) ≤ M / ω := by
    apply (le_div_iff₀ hω).mpr
    rw [mul_comm, ← tsum_mul_left]
    exact hscore.symm ▸ hmass
  refine (finiteVolumeBBFEncodeSelectedRow_norm_le_of_pinned_mass Γ τ hτ
    κ ρ s cGram hκ hρ hs hcGram ζ hζ heven a Fw S hS hpoint).trans
      ((mul_le_mul_of_nonneg_left hSbound (by positivity)).trans_eq ?_)
  have hp : (5 / 4 : ℝ) ^ (n + 2) * (5 / 4 : ℝ) ^ (2 * q) = ω⁻¹ := by
    rw [← pow_add, show n + 2 + 2 * q = q + q + (n + 2) by omega]
    dsimp only [ω]
    rw [← inv_pow, show (4 / 5 : ℝ)⁻¹ = 5 / 4 by norm_num]
  dsimp only [α, δ]
  rw [div_eq_mul_inv M ω, mul_pow, mul_pow, ← hp]
  ring

/-- The two lifted determinant estimates give a winding bound in the
actual half-scale selected chart. Rooting uses the retained zero
occurrence. The enlargement by 5/4 pays the degree reserve. -/
theorem sourceRGShellBounds_windingSelected_chart_norm_le
    (D : AdaptedInfraredCutoffData) (κ b cstar : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
        (N : ℝ), 0 < N →
        (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
        ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
        ∀ (k : ℕ) (c₁ cΓ cGram : ℝ) (g : Fin 2 → ℝ × ℝ → ℂ),
          ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
          SourceRGShellBounds D k κ c₁ cΓ g → cΓ ≤ cGram →
          cstar ≤ N * infraredScale D.shell k →
        ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          (A B : JetLeg × Q[Γ] → H),
        let s := infraredScale D.shell k
        let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
        (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
        (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
        let G := finiteVolumeBBFLiftedUnitPairing D τ g s cGram
        ∀ Λ : ℝ, 0 ≤ Λ →
        (∀ l m, Summable (fun z => ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z)) →
        (∀ l m, (∑' z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z) ≤ Λ / s ^ 2) →
        ∀ {r q f : ℕ} (hf : 2 ≤ f) (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + f))
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length),
        (a.words root).get (pivot root) = Fin.natAdd (q + q) ⟨0, by omega⟩ →
        ∀ (V : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
            (Fin (a.words i).length → ℤ × ℤ) → ℂ) (M : Fin (r + 1) → ℝ),
        (∀ i α x t, ‖V i α (fun j => x j + t)‖ = ‖V i α x‖) →
        let T (i : Fin (r + 1))
          (y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (y (pivot i)).2 = 0}) :=
          (s ^ 2)⁻¹ * jetPositionWeight (κ + c) s (fun j => (y.val j).2) *
            ‖V i (fun j => (y.val j).1) (fun j => (y.val j).2)‖
        (∀ i, Summable (T i)) → (∀ i, (∑' y, T i y) ≤ M i) →
        ∀ ρ : ℝ, ∀ hρ : 0 < ρ, ∀ hs : 0 < s, 0 < cGram →
        ∀ ζ : ℂ, ζ ≠ 0 → Even f →
        let F := finiteVolumeBBFWindingSelected Γ (q := q) a ⟨0, by omega⟩ V G J
        let α := (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
        let δ := (5 / 4 : ℝ) * (Real.sqrt cGram / ρ)
        let W := max (250 * (K * c₁ / cGram)) 2 *
          Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))
        ‖finiteVolumeBBFEncodeSelectedRow Γ τ κ ρ s cGram hρ hs ζ r q hf F‖ ≤ W *
          ((4 / ((r + 1).factorial : ℝ) * α ^ f * δ ^ (2 * q)) /
            (∏ i, ((a.words i).length.factorial : ℝ)) *
            ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
              Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
                ((∏ i, M i) * Λ ^ r))) := by
  obtain ⟨K, c, hK, hc, hres⟩ :=
    sourceRGShellBounds_liftedDatum_weighted_defect_le D κ b cstar hκ hb hb₁ hcstar
  refine ⟨K, c, hK, hc, ?_⟩
  intro Γ finQ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ hΛ hsum hline r q f hf
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, f = n + 2 := ⟨f - 2, by omega⟩
  intro a root pivot hpin V M hV T hT hM ρ hρ hs hcGram ζ hζ heven F α δ W
  let G₀ := fun l m : JetLeg × (ℤ × ℤ) => τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
    jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l m
  have hG : G₀ = G := by
    funext l m
    simp only [G₀, G, finiteVolumeBBFLiftedUnitPairing, jetKernelOneStepUnitPairing,
      jetKernelOneStepJetPairing, sourceRGShellPairing, jetKernelOneStepShellPairingData,
      jetKernelOneStepShellPairing, sub_zero]
  have hsum₀ : ∀ l m, Summable (fun z => ‖G₀ (l, z) (m, 0)‖ *
      jetKernelOneStepLineWeight (κ + c) s z) := by rw [hG]; exact hsum
  have hline₀ : ∀ l m, (∑' z, ‖G₀ (l, z) (m, 0)‖ *
      jetKernelOneStepLineWeight (κ + c) s z) ≤ Λ / s ^ 2 := by rw [hG]; exact hline
  have hm' := hres Γ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop A B hJ hA hB
    Λ hΛ hsum₀ hline₀ a root pivot V M hV hT hM
  dsimp only at hm'
  rw [show (fun l m : JetLeg × (ℤ × ℤ) => τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
      jetKernelOneStepUnitPairing (infraredScale D.shell k) cGram (sourceRGShellPairing D g).value l m)
        = G from hG, hpin] at hm'
  let R := (Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
    Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
      ((∏ i, M i) * Λ ^ r)
  have hbound := finiteVolumeBBFWindingSelected_chart_norm_le_of_score Γ τ hτ
    κ ρ s cGram hκ.le hρ hs hcGram ζ hζ heven a V G J (W * R) hm'.1 hm'.2
  let E := (4 / ((r + 1).factorial : ℝ) * α ^ (n + 2) * δ ^ (2 * q)) /
    (∏ i, ((a.words i).length.factorial : ℝ))
  refine hbound.trans_eq ?_
  change E * (W * R) = W * (E * R)
  ring

end TiltedIsing.Impl.RG
