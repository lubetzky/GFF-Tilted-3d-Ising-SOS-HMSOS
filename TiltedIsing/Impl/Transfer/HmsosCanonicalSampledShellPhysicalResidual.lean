-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellSourceGeometry
public import TiltedIsing.Impl.RG.CoefficientRgReferenceUniformLiftedWinding
import TiltedIsing.Impl.RG.JetKernelOneStepTreeWeights
import Mathlib.Tactic

/-! # Physical winding marks on selected source-bearing shell lifts -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory
open scoped InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem shell_diameter_le_append {m n : ℕ} (x : Fin m → ℤ × ℤ)
    (y : Fin n → ℤ × ℤ) : (jetPositionDiameter y : ℝ) ≤ jetPositionDiameter (Fin.append x y) := by
  have hsub : Set.range (rgIntegerDisplacement ∘ y) ⊆
      Set.range (rgIntegerDisplacement ∘ Fin.append x y) := by
    rintro _ ⟨j, rfl⟩
    exact ⟨Fin.natAdd m j, by simp [Function.comp_apply]⟩
  simpa only [Function.comp_def, ← jetKernelOneStep_diameter_eq_range] using
    Metric.diam_mono hsub (Set.finite_range _).isBounded

/-- The positive product on one physical Wick lift includes the fixed
source sites in the endpoint diameters. -/
@[expose] noncomputable def hmsosSampledShell_liftWeight
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (z : Fin (q + q + n) → ℤ × ℤ)
    (m : Fin (r + 1) → ℕ) (src : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (κ s : ℝ) : ℝ :=
  (∏ i, jetPositionWeight κ s (Fin.append (src i) (fun j => z ((a.words i).get j)))) *
    ∏ j : Fin h.1.val.toList.length, jetKernelOneStepLineWeight κ s
      (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j))) -
        z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j))))

private theorem shell_liftWeight_add
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (z : Fin (q + q + n) → ℤ × ℤ)
    (m : Fin (r + 1) → ℕ) (src : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (κ c s : ℝ) :
    hmsosSampledShell_liftWeight a h z m src κ s *
      hmsosSampledShell_liftWeight a h z m src c s =
        hmsosSampledShell_liftWeight a h z m src (κ + c) s := by
  simp only [hmsosSampledShell_liftWeight, jetPositionWeight, jetKernelOneStepLineWeight,
    add_mul, Real.exp_add, Finset.prod_mul_distrib]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The short-lift cofactor estimate and the long-lift spatial reserve
for the actual shell on a common source-bearing lift. Both sides
use the same selected lines and deletion history. The output weight
may include fixed sources alongside the retained fermions, and the
degree reserve is independent of the source locations. The constants
precede the adapted chart, size, twist, order, and positions (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_weightedResidual_le_of_quotientGram
    (κ Lmax b cstar : ℝ)
    (hκ : 0 < κ) (hInv : 1 ≤ Lmax) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ κ ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Lmax →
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
        (∀ l v, J l v = ⟪A l, B v⟫_ℂ) →
        (∀ l, ‖A l‖ ≤ 1) → (∀ v, ‖B v‖ ≤ 1) →
        ∀ {r q n d : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
          (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (root : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
          (m : Fin (r + 1) → ℕ) (src : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
          (output : Fin d → ℤ × ℤ) (coeff : ℂ),
        (∀ j, ∃ i v, output j = Fin.append (src i) (fun u => (z ((a.words i).get u)).2) v) →
        let proj := fun v : JetLeg × (ℤ × ℤ) => (v.1, (v.2 : Q[Γ]))
        let G := fun l v : JetLeg × (ℤ × ℤ) =>
          τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
            jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l v
        let C := jetKernelOneStepCovariance (fun l v => J (proj l) (proj v))
          (fun j => z (Fin.castAdd n j))
        let C₀ := jetKernelOneStepCovariance G (fun j => z (Fin.castAdd n j))
        let I (M : Matrix (Fin q) (Fin q) ℂ) :=
          ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
        let R := Real.sqrt (s * (b * N / (4 * Real.sqrt 2)))
        let W := hmsosSampledShell_liftWeight a h (fun j => (z j).2) m src (κ + c) s
        let ε := max (250 * (K * c₁ / cGram)) 2 * Real.exp (-c * R)
        let scale := ((4 / 5 : ℝ) ^ (q + q + n) * jetPositionWeight κ s output) / W
        (‖(scale : ℂ) * I C‖ ≤ 1 ∧ ‖(scale : ℂ) * I C₀‖ ≤ 1 ∧
          ‖(scale : ℂ) * I C - (scale : ℂ) * I C₀‖ ≤ ε) ∧
        (4 / 5 : ℝ) ^ (q + q + n) * jetPositionWeight κ s output *
          ‖coeff * (contractionCovarianceProduct C₀ h.2.val * (I C - I C₀))‖ ≤ ε *
            (‖coeff‖ * ‖contractionCovarianceProduct C₀ h.2.val‖ *
              hmsosSampledShell_liftWeight a h (fun j => (z j).2) m src (κ + c) s) := by
  obtain ⟨K, c, hK, hc, hcκ, hres⟩ :=
    coefficientRgReferenceShell_selectedResidual_uniform_of_inverseBound
      κ Lmax b cstar hκ hInv hb hb₁ hcstar
  refine ⟨K, c, hK, hc, hcκ, ?_⟩
  intro D hD Γ finQ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB r q n d a h root z m src output coeff hout proj G C C₀ I R Wgeo ε scale
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 ≤ s := S.scale_pos.le
  let x := fun j => (z j).2
  let child (i : Fin (r + 1)) := Fin.append (src i) (fun j => x ((a.words i).get j))
  let l (j : Fin h.1.val.toList.length) :=
    x (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j)))
  let w (j : Fin h.1.val.toList.length) :=
    x (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))
  let L := (∑ i, Real.sqrt (s * jetPositionDiameter (fun j => x ((a.words i).get j)))) +
    ∑ j, Real.sqrt (s * ‖rgIntegerDisplacement (l j - w j)‖)
  let W (η : ℝ) := hmsosSampledShell_liftWeight a h x m src η s
  have hbound := hres D hD Γ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    A B hJ hA hB a h root z
  have hdist (u v : ℤ × ℤ) :
      dist (rgIntegerDisplacement u) (rgIntegerDisplacement v) = ‖rgIntegerDisplacement (u - v)‖ := by
    rw [dist_eq_norm, show rgIntegerDisplacement (u - v) =
      rgIntegerDisplacement u - rgIntegerDisplacement v by ext <;> simp [rgIntegerDisplacement]]
  dsimp only at hbound
  simp_rw [← jetKernelOneStep_diameter_eq_range, hdist] at hbound
  let E := max (250 * (K * c₁ / cGram)) 2 * Real.exp (-c * R)
  change (4 / 5 : ℝ) ^ (q + q + n) * ‖I C - I C₀‖ ≤ E * Real.exp (c * L) at hbound
  have hcharge : Real.exp (c * L) ≤ W c := by
    have hdiam (i : Fin (r + 1)) :
        (jetPositionDiameter (fun j => x ((a.words i).get j)) : ℝ) ≤ jetPositionDiameter (child i) :=
      shell_diameter_le_append _ _
    dsimp only [W, L, hmsosSampledShell_liftWeight]
    have hsum : (∑ i, Real.sqrt (s * jetPositionDiameter (fun j => x ((a.words i).get j)))) ≤
        ∑ i, Real.sqrt (s * jetPositionDiameter (child i)) :=
      Finset.sum_le_sum fun i _ => Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hdiam i) hs)
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add hsum le_rfl) hc.le)).trans_eq ?_
    simp only [child, l, w, jetPositionWeight, jetKernelOneStepLineWeight, mul_add, Real.exp_add,
      Finset.mul_sum, Real.exp_sum]
  have houtput : jetPositionWeight κ s output ≤ W κ :=
    hmsosSampledShell_sourcePositionWeight_le a h root x m src output κ s hκ.le hs hout
  have hE : 0 ≤ E := mul_nonneg (zero_le_two.trans (le_max_right _ _)) (Real.exp_pos _).le
  have hW : 0 ≤ W c := by
    dsimp only [W, hmsosSampledShell_liftWeight, jetPositionWeight, jetKernelOneStepLineWeight]
    positivity
  have hwAdd : W κ * W c = W (κ + c) := shell_liftWeight_add a h x m src κ c s
  have hPure :
      (4 / 5 : ℝ) ^ (q + q + n) * jetPositionWeight κ s output * ‖I C - I C₀‖ ≤
        E * W (κ + c) := by
    calc
      _ = ((4 / 5 : ℝ) ^ (q + q + n) * ‖I C - I C₀‖) *
          jetPositionWeight κ s output := by ring
      _ ≤ (E * Real.exp (c * L)) * jetPositionWeight κ s output :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
      _ ≤ (E * W c) * W κ := mul_le_mul (mul_le_mul_of_nonneg_left hcharge hE) houtput
        (Real.exp_pos _).le (mul_nonneg hE hW)
      _ = E * W (κ + c) := by rw [← hwAdd]; ring
  have hWgeo : 0 < Wgeo := by
    dsimp only [Wgeo, hmsosSampledShell_liftWeight, jetPositionWeight, jetKernelOneStepLineWeight]
    positivity
  have hWc : 1 ≤ W c := by
    have hκ' : 0 ≤ c := hc.le
    dsimp only [W, hmsosSampledShell_liftWeight, jetPositionWeight, jetKernelOneStepLineWeight]
    exact one_le_mul_of_one_le_of_one_le
      (Finset.one_le_prod₀ fun i _ => Real.one_le_exp (by positivity))
      (Finset.one_le_prod₀ fun j _ => Real.one_le_exp (by positivity))
  have hscale : scale ≤ 1 := by
    apply (div_le_iff₀ hWgeo).mpr
    rw [one_mul]
    change (4 / 5 : ℝ) ^ (q + q + n) * jetPositionWeight κ s output ≤ W (κ + c)
    calc
      _ ≤ jetPositionWeight κ s output :=
        mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ (by norm_num) (by norm_num))
      _ ≤ W κ := houtput
      _ ≤ W κ * W c := le_mul_of_one_le_right (by
        dsimp only [W, hmsosSampledShell_liftWeight, jetPositionWeight, jetKernelOneStepLineWeight]
        positivity) hWc
      _ = _ := hwAdd
  have hscale₀ : 0 ≤ scale := by dsimp only [scale, jetPositionWeight]; positivity
  have hcscale : ‖(scale : ℂ)‖ = scale := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscale₀]
  let bslot (i : Fin q) := z (Fin.castAdd n (Fin.castAdd q i))
  let wslot (i : Fin q) := z (Fin.castAdd n (Fin.natAdd q i))
  have hTor : ‖I C‖ ≤ 1 := by
    rw [show C = fun i j => ⟪A (proj (bslot i)), B (proj (wslot j))⟫_ℂ
      from Matrix.ext (fun _ _ => hJ _ _)]
    exact wickResidualIntegral_unit_le h.1.val a.blackVertex a.whiteVertex h.2.val
      (fun i => A (proj (bslot i))) (fun i => B (proj (wslot i))) (fun _ => hA _) (fun _ => hB _)
  obtain ⟨H₀, hH₀, hinner₀, A₀, B₀, hG, hA₀, hB₀⟩ :=
    sourceRGShellBounds_gaugedBulk_unit_gram D k κ c₁ cΓ cGram g hg hcost τ hτ
  let _ := hH₀
  let _ := hinner₀
  have hPlan : ‖I C₀‖ ≤ 1 := by
    rw [show C₀ = fun i j => ⟪A₀ (bslot i), B₀ (wslot j)⟫_ℂ
      from Matrix.ext (fun _ _ => hG _ _)]
    exact wickResidualIntegral_unit_le h.1.val a.blackVertex a.whiteVertex h.2.val
      (fun i => A₀ (bslot i)) (fun i => B₀ (wslot i)) (fun _ => hA₀ _) (fun _ => hB₀ _)
  refine ⟨⟨by rw [norm_mul, hcscale]; exact mul_le_of_le_one_right hscale₀ hTor |>.trans hscale,
    by rw [norm_mul, hcscale]; exact mul_le_of_le_one_right hscale₀ hPlan |>.trans hscale,
    ?_⟩, ?_⟩
  · rw [← mul_sub, norm_mul, hcscale]
    change _ / Wgeo * _ ≤ ε
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hWgeo).mpr hPure
  · let M := ‖coeff‖ * ‖contractionCovarianceProduct C₀ h.2.val‖
    have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    calc
      _ = ((4 / 5 : ℝ) ^ (q + q + n) * jetPositionWeight κ s output * ‖I C - I C₀‖) * M := by
        simp only [norm_mul, M]
        ring
      _ ≤ (E * W (κ + c)) * M := mul_le_mul_of_nonneg_right hPure hM
      _ = _ := by change _ = E * (M * W (κ + c)); ring

end TiltedIsing.Impl.Transfer

end
