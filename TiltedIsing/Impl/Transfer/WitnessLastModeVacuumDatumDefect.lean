-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumWeightedDefect
import TiltedIsing.Impl.Transfer.LastModeMovingUniformWindingChart

/-! # Residual difference of one fully integrated vacuum datum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann MeasureTheory
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem vacuumDatum_unweighted_defect_le
    (κ b cstar Imax : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) (hI : 1 ≤ Imax)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ cap ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Imax →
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
        let G := fun l m : JetLeg × (ℤ × ℤ) =>
          τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
            jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l m
        ∀ Λ : ℝ, 0 ≤ Λ →
        (∀ l m, Summable (fun z => ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z)) →
        (∀ l m, (∑' z, ‖G (l, z) (m, 0)‖ * jetKernelOneStepLineWeight (κ + c) s z) ≤ Λ / s ^ 2) →
        ∀ {r q : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
          (V : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
            (Fin (a.words i).length → ℤ × ℤ) → ℂ) (M : Fin (r + 1) → ℝ),
        (∀ i α x t, ‖V i α (fun j => x j + t)‖ = ‖V i α x‖) →
        let T (i : Fin (r + 1))
          (y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (y (pivot i)).2 = 0}) :=
          (s ^ 2)⁻¹ * jetPositionWeight (κ + c) s (fun j => (y.val j).2) *
            ‖V i (fun j => (y.val j).1) (fun j => (y.val j).2)‖
        (∀ i, Summable (T i)) → (∀ i, (∑' y, T i y) ≤ M i) →
        let X := {z : Fin (q + q + 0) → JetLeg × (ℤ × ℤ) //
          (z ((a.words root).get (pivot root))).2 = 0}
        let proj := fun l : JetLeg × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ]))
        let C := fun z : X => jetKernelOneStepCovariance (fun l m => J (proj l) (proj m))
          (fun j => z.val (Fin.castAdd 0 j))
        let C₀ := fun z : X => jetKernelOneStepCovariance G (fun j => z.val (Fin.castAdd 0 j))
        let I (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (M : Matrix (Fin q) (Fin q) ℂ) :=
          ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
        let defect (z : X) (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :=
          ‖jetKernelOneStepInputProduct a V z.val *
            (contractionCovarianceProduct (C₀ z) h.2.val * (I h (C z) - I h (C₀ z)))‖
        let W := max (250 * (K * c₁ / cGram)) 2 *
          Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))
        Summable (fun z => ∑ h, defect z h) ∧
          (∑' z, ∑ h, defect z h) ≤ s ^ 2 * (5 / 4 : ℝ) ^ (2 * q) * (W *
            ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
              Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
                ((∏ i, M i) * Λ ^ r))) := by
  obtain ⟨K, c, hK, hc, hcle, hres⟩ :=
    lastMode_liftedDatum_uniform_of_inverseBound κ b cstar Imax hκ hb hb₁ hcstar hI cap hcap
  refine ⟨K, c, hK, hc, hcle, ?_⟩
  intro D hD Γ finQ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ hΛ hsum hline
    r q a root pivot V M hV T hT hM X proj C C₀ I defect W
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have h := hres D hD Γ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    A B hJ hA hB Λ hΛ hsum hline a root pivot V M hV hT hM
  let l (z : X) (i : Fin 0) := (z.val (Fin.natAdd (q + q) i)).2
  let B₀ := W * ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
    Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
      ((∏ i, M i) * Λ ^ r))
  let score (z : X) := ∑ h, (4 / 5 : ℝ) ^ (q + q + 0) *
    ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun i => (l z i : Q[Γ])) *
      defect z h)
  have score_eq : score = fun z => ∑ h, (4 / 5 : ℝ) ^ (q + q + 0) *
    ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun i => (l z i : Q[Γ]))) *
      defect z h := by
    funext z
    simp only [score, mul_assoc]
  have hscore : Summable score ∧ (∑' z, score z) ≤ B₀ := by
    simp only [score_eq]
    exact h
  exact witnessLastMode_vacuumScore_unweight Γ (fun z i => (l z i : Q[Γ]))
    κ s hs q defect B₀ hscore.1 hscore.2

/-- For one balanced occurrence family, the signed residual difference has
summable absolute mass over anchored lifts and compatible Wick histories.
The input masses are the masked degree norms of the incoming bulk kernels
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_liftedVacuumDatum_defect_le
    (κ b cstar Imax : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar) (hI : 1 ≤ Imax)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ cap ∧
      ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Imax →
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
        (N : ℝ), 0 < N →
        (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
        ∀ {p : Fin 2 → ℝ × ℝ} (θ : AddChar (ℤ × ℤ) ℂ),
        (∀ z, ‖θ z‖ = 1) →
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
        ∀ (ρ : ℝ), 0 < ρ →
        ∀ {r q : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
          (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
          (degree : Fin (r + 1) → ℕ) (hlen : ∀ i, (a.words i).length = degree i + 2)
          (heven : ∀ i, Even (degree i + 2))
          (col : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool)
          (bulk : Fin (r + 1) → JetKernel p)
          (hbulk : ∀ i, (bulk i).FiniteAt (κ + c) ρ s),
        let V (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
            (x : Fin (a.words i).length → ℤ × ℤ) :=
          witnessLastModeLiftedVacuumRow (bulk i) θ ρ s (degree i) (col i)
            (α ∘ (finCongr (hlen i)).symm) (x ∘ (finCongr (hlen i)).symm)
        let M (i : Fin (r + 1)) :=
          (ρ ^ (degree i + 2) * s ^ (((degree i + 2 : ℕ) : ℝ) / 2 - 2)) *
            ((bulk i).maskedDegreeNorm (κ + c) s (degree i)
              (jetKernelOneStepWordColorMask (col i))).toReal
        let X := {z : Fin (q + q + 0) → JetLeg × (ℤ × ℤ) //
          (z ((a.words root).get (pivot root))).2 = 0}
        let proj := fun l : JetLeg × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ]))
        let C := fun z : X => jetKernelOneStepCovariance (fun l m => J (proj l) (proj m))
          (fun j => z.val (Fin.castAdd 0 j))
        let C₀ := fun z : X => jetKernelOneStepCovariance G (fun j => z.val (Fin.castAdd 0 j))
        let I (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (M : Matrix (Fin q) (Fin q) ℂ) :=
          ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
        let defect (z : X) (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :=
          ‖jetKernelOneStepInputProduct a V z.val *
            (contractionCovarianceProduct (C₀ z) h.2.val * (I h (C z) - I h (C₀ z)))‖
        let W := max (250 * (K * c₁ / cGram)) 2 *
          Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))
        Summable (fun z => ∑ h, defect z h) ∧
          (∑' z, ∑ h, defect z h) ≤ s ^ 2 * (5 / 4 : ℝ) ^ (2 * q) * (W *
            ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
              Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
                ((∏ i, M i) * Λ ^ r))) := by
  obtain ⟨K, c, hK, hc, hcle, hres⟩ :=
    vacuumDatum_unweighted_defect_le κ b cstar Imax hκ hb hb₁ hcstar hI cap hcap
  refine ⟨K, c, hK, hc, hcle, ?_⟩
  intro D hD Γ finQ P N hN hshape p θ hθ τ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ hΛ hsum hline ρ hρ
    r q a root pivot degree hlen heven col bulk hbulk V M X proj C C₀ I defect W
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hV (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
      (x : Fin (a.words i).length → ℤ × ℤ) (u : ℤ × ℤ) :
      ‖V i α (fun j => x j + u)‖ = ‖V i α x‖ :=
    congrArg norm (witnessLastModeLiftedVacuumRow_translate
      (bulk i) θ ρ s (degree i) (col i) _ _ u)
  have mass (i : Fin (r + 1)) :=
    witnessLastMode_liftedVacuumRow_mass_cast (bulk i) θ hθ (κ + c) ρ s hρ hs
      (hbulk i) (degree i) (heven i) (col i) _ (hlen i) (pivot i)
  have hτ (w : Fin 2) (z : ℤ × ℤ) : ‖τ w z‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p w) z * θ z‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  exact hres D hD Γ P N hN hshape τ hτ k c₁ cΓ cGram g hm hg hcost hstop
    A B hJ hA hB Λ hΛ hsum hline a root pivot V M hV
    (fun i => (mass i).1) (fun i => (mass i).2.le)

end TiltedIsing.Impl.Transfer
