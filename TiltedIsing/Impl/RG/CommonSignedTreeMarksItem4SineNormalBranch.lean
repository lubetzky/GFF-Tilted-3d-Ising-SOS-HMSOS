-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveContractEnvelope

/-! # Normal sine branching sum on the outer parameter set -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- The perturbed positive shell's signed sine branching values share a
summable pretrim envelope. The input profiles bound the component-summed
mass on each literal complete colour, and the Wick reserve pays all
unbounded child degrees. -/
theorem KernelChart.item4_sineNormalBranch_of_colorEnvelope [JetSamplingKernel] :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ (D : KernelChart) (hD : D.loc = .sine) {j : ℕ} {I Y : Type} (U : Set Y)
        (H : Y → Hist (j + 1)) (K : I → Y → JetKernel D.p) (tag : I → Bool)
        (g : Y → JetKernelOneStepPairingData D.p),
        JetSamplingKernel.Valid D.shell (j + 2) →
        ∀ {b c₁ cΓ radius a q : ℝ},
          0 < b → 0 < c₁ → 0 < cΓ → 0 ≤ radius → 0 ≤ a → 0 < q → q < 1 →
          a + 4 * (Real.sqrt cΓ / b / q) ≤ 1 →
          let s := infraredScale D.shell (j + 1)
          let ζ (y : Y) := 1 + KernelChart.z (H y)
          let R (y : Y) : KernelRoots D.p := ⟨I, fun i => K i y, tag⟩
          let A := Unit ⊕ Unit ⊕ Unit ⊕ I
          (∀ y ∈ U, ∃ S : JetKernelTreeShellControl (g y) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ,
            S.HasDisplacementBound radius) →
          (∀ y ∈ U, ∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (x : Pt) := ‖sineWickCovariance (g y).value a b (l, x) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
            Summable G ∧ (∑' x, G x) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
          (∀ y ∈ U, ζ y ≠ 0 ∧ 1 / Real.sqrt (2 * ‖ζ y‖) ≤ q * a) →
          (∀ y ∈ U, ∀ i, wickJoinedNormAt (K i y) κ b s < ⊤) →
          ∀ (C : (i : A) → (n : ℕ) → (Fin (n + 2) → Bool) → ℝ)
            (m : A → ℝ) (x : ℝ),
            (∀ i n c, 0 ≤ C i n c) → (∀ i, 0 ≤ m i) → 0 ≤ x →
            (∀ i n, (∑ c, C i n c) ≤ m i) →
            (∑' i, ENNReal.ofReal (m i)) ≤ ENNReal.ofReal x →
            (∀ y ∈ U, ∀ i n c, (∑ u : sineAddressComponents i,
              ∑ l : Fin (n + 2) → JetLeg,
                if jetKernelOneStepWordColorMask c l then
                  sineBranchDegreeWeight b s (n + 2) *
                    D.sineInputChargedSlice (H y) (R y) i u κ s radius l else 0) ≤ C i n c) →
            let G := ∑' n : ℕ, q ^ (n + 2)
            (c₁ / cΓ) * (G * x) ≤ 1 →
            ∃ w : ((k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → A)) → ℝ,
              (∀ i, 0 ≤ w i) ∧ Summable w ∧ (∑' i, w i) ≤ 2 * (c₁ / cΓ) * (G * x) ^ 2 ∧
              ∀ y ∈ U, ∀ i, let V := D.rootInput (H y) ((R y).insert (D.oldLocal (H y)))
                let o := (JetKernel.oneStepColorContraction (rescalePairing (g y) (ζ y)) (i.1 + 2)
                  i.2.1 (fun l => V.term (i.2.2 l))).smul ((i.1 + 2).factorial : ℂ)⁻¹
                (wickJoinedReweight o κ s).pretrimNorm κ b s ≤ ENNReal.ofReal (w i) := by
  obtain ⟨cap, hcap, hrow⟩ := KernelChart.item4_sineBranch_pretrim_le_of_colorProfile
  refine ⟨cap, hcap, ?_⟩
  intro κ hκ hk D hD j I Y U H K tag g hv b c₁ cΓ radius a q hb hc₁ hcΓ hr ha hq hq₁
    hreserve s ζ R A hShell hline hζ hK C m x hC hm hx hCs hMass hbound G hSmall
  let τ := Real.sqrt cΓ / b / q
  let lam := c₁ / cΓ
  let B (i : A) (n : ℕ) := q ^ (n + 2) * m i
  let C' (i : A) (n : ℕ) (c : Fin (n + 2) → Bool) := q ^ (n + 2) * C i n c
  obtain ⟨hG₀, hB, hBs, hBmass⟩ := item4_geometricChildEnvelope_mass q hq.le hq₁ m hm x hx hMass
  have hC' i n c : 0 ≤ C' i n c := mul_nonneg (pow_nonneg hq.le _) (hC i n c)
  have hC's i n : (∑ c, C' i n c) ≤ B i n := by
    change (∑ c, q ^ (n + 2) * C i n c) ≤ _
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hCs i n) (pow_nonneg hq.le _)
  let Ix := (k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → A)
  let w (i : Ix) :=
    sineBranchWeight i.2.1 a τ lam * ∏ l, C' (i.2.2 l) (i.2.1.degree l) (i.2.1.color l)
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hlam : 0 ≤ lam := div_nonneg hc₁.le hcΓ.le
  obtain ⟨hws, hwm⟩ := item4_sineBranchEnvelope_sum_of_colorProfile B hB hBs C' hC' hC's
    ha hτ hlam hreserve (mul_nonneg hG₀ hx) hSmall hBmass
  have hw₀ (i : Ix) : 0 ≤ w i := by
    unfold w sineBranchWeight
    exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun l _ => hC' _ _ _))
  refine ⟨w, hw₀, hws, hwm, ?_⟩
  intro y hy i V o
  obtain ⟨S, hS⟩ := hShell y hy
  have h := hrow κ hκ hk D hD (H y) (R y) (g y) hv S hS hr rfl hb (hK y hy)
    (hline y hy) (hζ y hy).1 (hζ y hy).2 i.2.1 i.2.2
    (fun l => C (i.2.2 l) (i.2.1.degree l) (i.2.1.color l))
    (fun l => hbound y hy (i.2.2 l) (i.2.1.degree l) (i.2.1.color l))
  refine h.trans_eq ?_
  congr 1
  have hτeq : Real.sqrt cΓ / b = q * τ := by dsimp only [τ]; field_simp
  rw [hτeq, item4_sineBranchWeight_degree_payment, mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]

end TiltedIsing.Impl.RG.Packet3
