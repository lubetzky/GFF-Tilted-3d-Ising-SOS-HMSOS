-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointAnchoredShellSum
public import TiltedIsing.Impl.Transfer.WitnessEndpointShellDatumRows
import Mathlib.Tactic

/-! # The marked winding estimate with bulk and distinguished rows -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann MeasureTheory
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- One absolute marked row and the physical normalized ordinary
rows give the summed majorant for the signed shell defect. The
ordinary row masses are the colour-masked bulk input norms and
the marked row pays the displacement from the source only once
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_shellDatum_anchoredDefect_sum_le
    (D : AdaptedInfraredCutoffData) (κ b cstar : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ cap ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
        (N : ℝ), 0 < N →
        (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
        ∀ {p : Fin 2 → ℝ × ℝ} (θ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖θ z‖ = 1) →
        let τ := finiteVolumeBBFFlavorTwist p θ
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
        let G := fun l m : JetLeg × (ℤ × ℤ) =>
          τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
            jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l m
        ∀ Λ : ℝ, 0 ≤ Λ →
        (∀ l m, Summable (fun z => ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z)) →
        (∀ l m, (∑' z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z) ≤ Λ / s ^ 2) →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
          (degree : Fin (r + 1) → ℕ) (hlen : ∀ i, (a.words i).length = degree i + 2)
          (heven : ∀ i, i ≠ root → Even (degree i + 2))
          (col : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool)
          (ρ : ℝ) (hρ : 0 < ρ)
          (bulk : Fin (r + 1) → JetKernel p) (hbulk : ∀ i, i ≠ root → (bulk i).FiniteAt (κ + c) ρ s)
          (marked : (Fin (a.words root).length → JetLeg) → (Fin (a.words root).length → ℤ × ℤ) → ℂ)
          (Broot : ℝ),
        let mass (z : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) :=
          (s ^ 2)⁻¹ *
            (jetPositionWeight (κ + c) s (fun j => (z j).2 - (z (pivot root)).2) *
              jetKernelOneStepLineWeight κ s (-(z (pivot root)).2)) *
            ‖marked (fun j => (z j).1) (fun j => (z j).2)‖
        Summable mass → (∑' z, mass z) ≤ Broot →
        let V (i : Fin (r + 1)) :
            (Fin (a.words i).length → JetLeg) → (Fin (a.words i).length → ℤ × ℤ) → ℂ :=
          if hi : i = root then hi.symm ▸ marked else
            fun α x => witnessLastModeLiftedVacuumRow (bulk i) θ ρ s (degree i) (col i)
              (α ∘ (finCongr (hlen i)).symm) (x ∘ (finCongr (hlen i)).symm)
        let M (i : Fin (r + 1)) :=
          (ρ ^ (degree i + 2) * s ^ (((degree i + 2 : ℕ) : ℝ) / 2 - 2)) *
            ((bulk i).maskedDegreeNorm (κ + c) s (degree i)
              (jetKernelOneStepWordColorMask (col i))).toReal
        let X := Σ _ : ℤ × ℤ, {z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) //
          (z ((a.words root).get (pivot root))).2 = 0}
        let word (z : X) := fun j => ((z.2.val j).1, (z.2.val j).2 + z.1)
        let proj := fun l : JetLeg × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ]))
        let C := fun z : X => jetKernelOneStepCovariance (fun l m => J (proj l) (proj m))
          (fun j => word z (Fin.castAdd n j))
        let C₀ := fun z : X => jetKernelOneStepCovariance G (fun j => word z (Fin.castAdd n j))
        let I (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (M : Matrix (Fin q) (Fin q) ℂ) :=
          ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
        let score := fun (z : X) (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) =>
          (4 / 5 : ℝ) ^ (q + q + n) * ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
            (fun i : Fin (n + 1) => (Fin.cases (0 : ℤ × ℤ)
              (fun j => (word z (Fin.natAdd (q + q) j)).2) i : Q[Γ]))) *
              ‖jetKernelOneStepInputProduct a V (word z) *
                (contractionCovarianceProduct (C₀ z) h.2.val * (I h (C z) - I h (C₀ z)))‖
        let W := max (250 * (K * c₁ / cGram)) 2 *
          Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))
        Summable (fun z => ∑ h, score z h) ∧
          (∑' z, ∑ h, score z h) ≤ W *
            ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
              Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
                ((Broot * ∏ i ∈ Finset.univ.erase root, M i) * Λ ^ r)) := by
  obtain ⟨K, c, hK, hc, hcle, hdefect⟩ :=
    witnessEndpoint_anchoredLift_defect_sum_le D κ b cstar hκ hb hb₁ hcstar cap hcap
  refine ⟨K, c, hK, hc, hcle, ?_⟩
  intro Γ finQ P N hN hshape p θ hθ τ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ hΛ hsum hline r q n a root pivot degree hlen heven col
    ρ hρ bulk hbulk marked Broot mass hmass hmarked V M X word proj C C₀ I score W
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hτ (w : Fin 2) (v : ℤ × ℤ) : ‖τ w v‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) v * θ v‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  obtain ⟨htrans, hrows, hmassle, hmasssum, hroot⟩ :=
    witnessEndpoint_shellDatumRows_mass θ hθ κ c ρ s hρ hs a root pivot degree hlen heven col
      bulk hbulk marked Broot hmass hmarked
  obtain ⟨hsum', hle⟩ := hdefect Γ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    A B hJ hA hB Λ hΛ hsum hline a root pivot V _
    (fun i hi α x t => congrArg norm (htrans i hi α x t)) hrows hmassle hmasssum
  refine ⟨hsum', hle.trans ?_⟩
  have hW : 0 ≤ W := mul_nonneg (zero_le_two.trans (le_max_right _ _)) (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hroot (pow_nonneg hΛ _)) (Nat.cast_nonneg _)) hW

end TiltedIsing.Impl.Transfer
