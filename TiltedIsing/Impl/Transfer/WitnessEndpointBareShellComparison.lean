-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareShellWinding
public import TiltedIsing.Impl.Transfer.WitnessEndpointShellSignedRows
import TiltedIsing.Impl.Transfer.WitnessEndpointAbsoluteLiftSum
import Mathlib.Tactic

/-! # Signed shell comparison for one occurrence family of the actual insertion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge MeasureTheory
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Absolute readout mass is bounded by the lifted mass, separately on
each quotient fibre. The signed differences are compared before taking norms. -/
private theorem witnessEndpoint_weightedDefect_le_of_fibers
    {Z X H : Type*} [Fintype Z] [Fintype H]
    (project : X → Z) (weight : Z → ℝ) (torus : H → Z → ℂ)
    (planar defect : H → X → ℂ) (hw : ∀ z, 0 ≤ weight z)
    (hsum : Summable (fun v => ∑ h, weight (project v) * ‖defect h v‖))
    (hfibre : ∀ h z, Summable (fun v : {v // project v = z} => ‖defect h v.val‖))
    (hsigned : ∀ h z, torus h z - (∑' v : {v // project v = z}, planar h v.val) =
      ∑' v : {v // project v = z}, defect h v.val) :
    (∑ h, ∑ z, weight z * ‖torus h z - ∑' v : {v // project v = z}, planar h v.val‖) ≤
      ∑' v, ∑ h, weight (project v) * ‖defect h v‖ := by
  let E := Equiv.sigmaFiberEquiv project
  let mass (h : H) (v : X) := weight (project v) * ‖defect h v‖
  have hnonneg (h : H) (v : X) : 0 ≤ mass h v := mul_nonneg (hw _) (norm_nonneg _)
  have hmass (h : H) : Summable (mass h) :=
    hsum.of_nonneg_of_le (hnonneg h) fun v =>
      Finset.single_le_sum (fun i _ => hnonneg i v) (Finset.mem_univ h)
  have hf (h : H) (z : Z) :
      (∑' v : {v // project v = z}, mass h v.val) =
        weight z * ∑' v : {v // project v = z}, ‖defect h v.val‖ := by
    rw [← tsum_mul_left]
    exact tsum_congr fun v => by simp only [mass, v.property]
  have htotal (h : H) :
      (∑ z, ∑' v : {v // project v = z}, mass h v.val) = ∑' v, mass h v := by
    have hs := E.summable_iff.mpr (hmass h)
    calc
      _ = ∑' z, ∑' v : {v // project v = z}, mass h v.val := (tsum_fintype _).symm
      _ = ∑' v, (mass h ∘ E) v := hs.tsum_sigma.symm
      _ = _ := E.tsum_eq (mass h)
  calc
    _ ≤ ∑ h, ∑ z, ∑' v : {v // project v = z}, mass h v.val := by
      apply Finset.sum_le_sum
      intro h _
      apply Finset.sum_le_sum
      intro z _
      rw [hsigned h z, hf h z]
      exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hfibre h z)) (hw z)
    _ = ∑ h, ∑' v, mass h v := Finset.sum_congr rfl fun h _ => htotal h
    _ = _ := (Summable.tsum_finsetSum (fun h _ => hmass h)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The signed quotient-minus-planar shell term for a fixed occurrence family
is bounded by the winding majorant of its actual first-integrated insertion.
The quotient coefficients are evaluated on the original words. The lifted
words are relative to the insertion source, and the quotient output weight
is anchored at that source. Both sides use the same lift as the winding estimate
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareShell_signedComparison_le_of_insertionNorm
    (D : AdaptedInfraredCutoffData) (κ b cstar : ℝ)
    (hκ : 0 < κ) (hb : 0 < b) (hb₁ : b ≤ 1) (hcstar : 0 < cstar)
    (cap : ℝ) (hcap : 0 < cap) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ cap ∧
      ∀ (T : RGTorusShape),
        let Γ := torusFirstStepModePeriodLattice T
        ∀ (P : InfraredTorusPeriodBasis Γ) (N : ℝ), 0 < N →
        (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
        ∀ {p : Fin 2 → ℝ × ℝ} (θ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖θ z‖ = 1) →
        let τ := finiteVolumeBBFFlavorTwist p θ
        ∀ (k : ℕ) (c₁ cΓ cGram : ℝ) (g : Fin 2 → ℝ × ℝ → ℂ),
          ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
          ∀ (hg : SourceRGShellBounds D k κ c₁ cΓ g), cΓ ≤ cGram →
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
          (_heven : ∀ i, i ≠ root → Even (degree i + 2))
          (col : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool)
          (ρ : ℝ) (_hρ : 0 < ρ)
          (bulk : Fin (r + 1) → JetKernel p) (_hbulk : ∀ i, i ≠ root → (bulk i).FiniteAt (κ + c) ρ s),
        ∀ {sites d : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
          (out : Fin (2 * sites) → QuotientHexVertex (rgPeriodLattice T.basis))
          (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
          (Y : Algebra sites) (hY : SpatialKernelColourBalanced out Y),
          ∀ (xQ : QuotientHexVertex (rgPeriodLattice T.basis)) (x₀ : HexCoord),
          (hx₀ : (x₀ : HexCoord ⧸ rgPeriodLattice T.basis) = xQ.1) →
          ∀ (lift : Fin (2 * sites) → HexCoord),
          (hlift : ∀ j, (lift j : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1) →
          ∀ (α₀ c₀ cMark : ℝ) (hcMark : 0 < cMark) (hcm : 2 * cMark ≤ c₀)
          (ha : (2 * κ + cap) * Real.sqrt s ≤ α₀),
          ∀ (hsize : (a.words root).length ≤ 2 * sites) (hroot : Even (a.words root).length),
        ∀ (hfinite : ∀ i, (bulk i).FiniteAt κ ρ s),
        let m := (a.words root).length
        let origin := -torusFirstStepModeCoordinates x₀
        let Broot := singleInsertionNorm out α₀ c₀ xQ Y / (s ^ 2 * cMark ^ m)
        let marked := witnessEndpointBareCenteredRow y cut out grid p
            Y hY xQ x₀ hx₀ lift hlift α₀ c₀ cMark κ cap s
            hcMark hcm hκ.le hcap.le (by obtain ⟨S⟩ := hg.1.2; exact S.scale_pos) ha
            m (by change 0 < (a.words root).length; rw [hlen]; omega) hsize hroot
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
        let Z := Fin (q + q + n) → JetLeg × Q[Γ]
        let project (z : X) : Z := proj ∘ word z
        let C (z : Z) := jetKernelOneStepCovariance J (fun j => z (Fin.castAdd n j))
        let G₀ := fun l m : JetLeg × (ℤ × ℤ) =>
          let v := l.2 - m.2
          τ (infraredLabelFlavor l.1.1) v *
            jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l.1, v) (m.1, 0)
        let C₀ (z : X) := jetKernelOneStepCovariance G₀ (fun j => word z (Fin.castAdd n j))
        let I (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
          (M : Matrix (Fin q) (Fin q) ℂ) :=
          ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
            (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
        let qcoeff (v : Fin m → JetLeg × Q[Γ]) :=
          ∑ i : WitnessBareSiteWords sites,
            if witnessBareSiteWord out i =
              List.ofFn (fun j => ((v j).1, (v j).2 + (origin : Q[Γ]))) then
              witnessBareSiteCoefficient y (1 / Real.sqrt cut.cutoff.d.1)
                (Real.sqrt cut.cutoff.d.1) out Y i else 0
        let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
          (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
        let phase := fun (d : ℕ) (α : Fin (d + 2) → JetLeg) (j : Fin (d + 1)) =>
          (χ (α j.succ)).compAddMonoidHom Γ.subtype
        ∀ (hs : 0 < s) (hphase : ∀ d α j γ, ‖phase d α j γ‖ = 1),
        let u := fun i => (bulk i).periodizedChart Γ phase hphase κ ρ s hκ.le _hρ hs (hfinite i)
        let e := fun i => finCongr (hlen i)
        let U (z : Z) (i : Fin (r + 1)) := if i = root then
          qcoeff (fun j => z ((a.words root).get j))
        else
          let l (j : Fin (degree i + 2)) := z ((a.words i).get ((e i).symm j))
          ((degree i + 2).factorial : ℂ)⁻¹ *
            finiteVolumeBBFRescaledInput Γ τ κ s (u i) (degree i) (col i)
              (fun j => (l j).1) (fun j => (l j).2)
        let planar (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (z : X) :=
          jetKernelOneStepInputProduct a V (word z) *
            (contractionCovarianceProduct (C₀ z) h.2.val * I h (C₀ z))
        let W := max (250 * (K * c₁ / cGram)) 2 *
          Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))
        let anchor := (origin : Q[Γ])
        let physicalProject (v : X) : Z := fun j => ((project v j).1, (project v j).2 + anchor)
        let physicalInput (z : Z) (i : Fin (r + 1)) := if i = root then
          ∑ j : WitnessBareSiteWords sites,
            if witnessBareSiteWord out j = List.ofFn (fun l => z ((a.words root).get l)) then
              witnessBareSiteCoefficient y (1 / Real.sqrt cut.cutoff.d.1)
                (Real.sqrt cut.cutoff.d.1) out Y j else 0
        else U z i
        let physicalTorus (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (z : Z) :=
          (∏ i, physicalInput z i) * (contractionCovarianceProduct (C z) h.2.val * I h (C z))
        let physicalWeight (z : Z) := (4 / 5 : ℝ) ^ (q + q + n) *
          ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
            (Fin.cases anchor (fun j => (z (Fin.natAdd (q + q) j)).2)))
        (∑ h, ∑ z : Z, physicalWeight z *
          ‖physicalTorus h z - ∑' v : {v : X // physicalProject v = z}, planar h v.val‖) ≤ W *
            ((Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
              Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
                ((Broot * ∏ i ∈ Finset.univ.erase root, M i) * Λ ^ r)) := by
  obtain ⟨K, c, hK, hc, hcle, hwind⟩ :=
    witnessEndpoint_bareShell_anchoredDefect_sum_le_of_insertionNorm
      D κ b cstar hκ hb hb₁ hcstar cap hcap
  refine ⟨K, c, hK, hc, hcle, ?_⟩
  intro T Γ P N hN hshape p θ hθ τ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ hΛ hsum hline r q n a root pivot degree hlen heven col
    ρ hρ bulk hbulk sites d y cut out grid Y hY xQ x₀ hx₀ lift hlift α₀ c₀ cMark hcMark hcm ha
    hsize hroot hfinite m origin Broot marked
  obtain ⟨hmarked, hwindsum, hwindle⟩ :=
    hwind T P N hN hshape θ hθ k c₁ cΓ cGram g hm hg hcost hstop A B hJ hA hB
      Λ hΛ hsum hline a root pivot degree hlen heven col ρ hρ bulk hbulk
      y cut out grid Y hY xQ x₀ hx₀ lift hlift α₀ c₀ cMark hcMark hcm ha hsize hroot
  intro V M X word proj Z project C G₀ C₀ I qcoeff χ phase hs hphase u e U planar W
    anchor physicalProject physicalInput physicalTorus physicalWeight
  let weight (z : Z) := (4 / 5 : ℝ) ^ (q + q + n) *
    ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
      (Fin.cases 0 (fun j => (z (Fin.natAdd (q + q) j)).2)))
  let torus (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (z : Z) :=
    (∏ i, U z i) * (contractionCovarianceProduct (C z) h.2.val * I h (C z))
  let defect (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (v : X) :=
    jetKernelOneStepInputProduct a V (word v) *
      (contractionCovarianceProduct (C₀ v) h.2.val * (I h (C (project v)) - I h (C₀ v)))
  have hmark (z : Fin m → JetLeg × Q[Γ]) :
      HasSum (fun v : {v : Fin m → JetLeg × (ℤ × ℤ) // (fun j => proj (v j)) = z} =>
        marked (fun j => (v.val j).1) (fun j => (v.val j).2)) (qcoeff z) ∧
      Summable (fun v : {v : Fin m → JetLeg × (ℤ × ℤ) // (fun j => proj (v j)) = z} =>
        ‖marked (fun j => (v.val j).1) (fun j => (v.val j).2)‖) := by
    let shift (v : Fin m → JetLeg × Q[Γ]) := fun j => ((v j).1, (v j).2 + (origin : Q[Γ]))
    let E : {v : Fin m → JetLeg × (ℤ × ℤ) // (fun j => proj (v j)) = z} ≃
        {v : Fin m → JetLeg × (ℤ × ℤ) //
          (fun j => ((v j).1, (((v j).2 + origin : ℤ × ℤ) : Q[Γ]))) = shift z} :=
      Equiv.subtypeEquivRight fun v => by
        rw [funext_iff, funext_iff]
        apply forall_congr'
        intro j
        simp only [proj, shift, QuotientAddGroup.mk_add, Prod.ext_iff, add_left_inj]
    obtain ⟨hsgn, habs⟩ := hmarked (shift z)
    exact ⟨E.hasSum_iff.mpr hsgn, E.summable_iff.mpr habs⟩
  have hchannel (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (z : Z) :
      Summable (fun v : {v : X // project v = z} => ‖defect h v.val‖) ∧
      torus h z - (∑' v : {v : X // project v = z}, planar h v.val) =
        ∑' v : {v : X // project v = z}, defect h v.val := by
    have hsur (i : Fin (r + 1)) :
        ∃ v : ℤ × ℤ, (v : Q[Γ]) = (z ((a.words i).get (pivot i))).2 :=
      QuotientAddGroup.mk_surjective _
    choose base hbase using hsur
    let E := witnessEndpoint_rootDisplacementEquiv ((a.words root).get (pivot root))
    let F : {v : X // project v = z} ≃
        {v : Fin (q + q + n) → JetLeg × (ℤ × ℤ) // ∀ j, proj (v j) = z j} :=
      E.subtypeEquiv (fun _ => by rw [funext_iff]; rfl)
    have hm' : jetWickAdaptedRadius D k < Real.pi := by
      unfold jetWickAdaptedRadius
      exact (mul_le_mul_of_nonneg_left (by linarith : 2 * s ≤ 4 * s) (norm_nonneg _)).trans_lt hm
    obtain ⟨_, habs, heq⟩ :=
      witnessEndpoint_quotientTree_sub_eq_absoluteLiftSum_of_periodizedRows
        Γ p θ hθ D k κ c₁ cΓ cGram g hm' hg hcost a h root z pivot base hbase degree hlen
        heven col ρ hκ.le hρ hs bulk hfinite
        (fun v => marked (fun j => (v j).1) (fun j => (v j).2)) qcoeff 1 hmark hphase
    let Cabs (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      jetKernelOneStepCovariance G₀ (fun j => v (Fin.castAdd n j))
    let lp (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      jetKernelOneStepInputProduct a V v *
        (contractionCovarianceProduct (Cabs v) h.2.val * I h (Cabs v))
    let ld (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :=
      jetKernelOneStepInputProduct a V v *
        (contractionCovarianceProduct (Cabs v) h.2.val * (I h (C z) - I h (Cabs v)))
    let Q := {v : Fin (q + q + n) → JetLeg × (ℤ × ℤ) // ∀ j, proj (v j) = z j}
    have hF (v : {v : X // project v = z}) : ld (F v).val = defect h v.val := by
      have hv := congrArg C v.property
      change ld (word v.val) = _
      simp only [ld, defect, hv]
      rfl
    have hLp : (∑' v : {v : X // project v = z}, planar h v.val) = ∑' v : Q, lp v.val :=
      F.tsum_eq (fun v : Q => lp v.val)
    have hLd : (∑' v : {v : X // project v = z}, defect h v.val) = ∑' v : Q, ld v.val := by
      simpa only [hF] using F.tsum_eq (fun v : Q => ld v.val)
    have hsigned : torus h z - (∑' v : Q, lp v.val) = ∑' v : Q, ld v.val := by
      dsimp only [torus, U, lp, ld, C, Cabs, I, J, τ, s, V, u, e, χ, phase, Q, proj, G₀]
      simpa only [one_mul] using heq
    have hsum : Summable (fun v : Q => ‖ld v.val‖) := by
      dsimp only [ld, Cabs, C, I, J, τ, s, V, Q, proj, G₀]
      simpa only [one_mul] using habs
    refine ⟨?_, by rw [hLp, hLd]; exact hsigned⟩
    simpa only [Function.comp_def, hF] using F.summable_iff.mpr hsum
  have hpair (l m : JetLeg × (ℤ × ℤ)) :
      G₀ l m = G l m := by
    have hshift := (sourceRGShellPairing D g).translate (-m.2) l m
    simp only [add_neg_cancel] at hshift
    simp only [G₀, G, jetKernelOneStepUnitPairing,
      jetKernelOneStepJetPairing, sub_eq_add_neg, hshift]
  have hC₀ (v : X) : C₀ v = jetKernelOneStepCovariance G
      (fun j => word v (Fin.castAdd n j)) := by
    unfold C₀
    rw [show G₀ = G from funext fun l =>
      funext fun m => hpair l m]
  have hw (z : Z) : 0 ≤ weight z := by
    unfold weight finiteVolumeJetBBFPositionWeight
    positivity
  let weighted (v : X) (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :=
    (weight (project v) : ℂ) * defect h v
  have hpos (v : X) :
      (fun i : Fin (n + 1) => (Fin.cases (0 : ℤ × ℤ)
          (fun j => (word v (Fin.natAdd (q + q) j)).2) i : Q[Γ])) =
        Fin.cases 0 (fun j => (project v (Fin.natAdd (q + q) j)).2) := by
    funext i
    exact Fin.cases rfl (fun j => rfl) i
  have hnorm (v : X) (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
      ‖weighted v h‖ =
        (4 / 5 : ℝ) ^ (q + q + n) * ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
          (fun i : Fin (n + 1) => (Fin.cases (0 : ℤ × ℤ)
            (fun j => (word v (Fin.natAdd (q + q) j)).2) i : Q[Γ]))) *
            ‖jetKernelOneStepInputProduct a V (word v) *
              (contractionCovarianceProduct (jetKernelOneStepCovariance G
                (fun j => word v (Fin.castAdd n j))) h.2.val *
                (I h (C (project v)) - I h (jetKernelOneStepCovariance G
                  (fun j => word v (Fin.castAdd n j)))))‖ := by
    unfold weighted
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _)]
    rw [hpos]
    simp only [weight, defect, hC₀]
  have hmass :
      (∑' v, ∑ h, ‖weighted v h‖) ≤ W *
        ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
          Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = i})) : ℝ) *
          ((Broot * ∏ i ∈ Finset.univ.erase root, M i) * Λ ^ r)) := by
    rw [show (∑' v, ∑ h, ‖weighted v h‖) = _ from
      tsum_congr fun v => Finset.sum_congr rfl fun h _ => hnorm v h]
    exact hwindle
  have hsumWeighted : Summable (fun v : X => ∑ h, ‖weighted v h‖) := by
    exact hwindsum.congr (fun v => (Finset.sum_congr rfl fun h _ => hnorm v h).symm)
  have hnormWeighted (v : X) (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
      ‖weighted v h‖ = weight (project v) * ‖defect h v‖ := by
    simp only [weighted, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _)]
  have hbound := witnessEndpoint_weightedDefect_le_of_fibers
    project weight torus planar defect hw (by simpa only [hnormWeighted] using hsumWeighted)
    (fun h z => (hchannel h z).1) (fun h z => (hchannel h z).2)
  let E : Z ≃ Z := Equiv.piCongrRight fun _ =>
    Equiv.prodCongr (Equiv.refl JetLeg) (Equiv.addRight anchor)
  have hE (z : Z) (j : Fin (q + q + n)) : E z j = ((z j).1, (z j).2 + anchor) := rfl
  have hshiftC (z : Z) : C (E z) = C z := by
    ext i j
    dsimp only [C, jetKernelOneStepCovariance]
    simp only [hE, J, finiteVolumeJetBBFUnitPairing, add_sub_add_right_eq_sub]
  have hshiftU (z : Z) (i : Fin (r + 1)) : physicalInput (E z) i = U z i := by
    by_cases hi : i = root
    · simp only [physicalInput, U, hi, ite_true, qcoeff, hE, anchor]
      rfl
    · simp only [physicalInput, U, hi, ite_false, hE, finiteVolumeBBFRescaledInput_translate]
  have hshiftT (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (z : Z) :
      physicalTorus h (E z) = torus h z := by
    simp only [physicalTorus, torus, hshiftU, hshiftC]
  have hshiftW (z : Z) : physicalWeight (E z) = weight z := by
    have hz : Fin.cases anchor (fun j => (E z (Fin.natAdd (q + q) j)).2) =
        fun j => Fin.cases 0 (fun l => (z (Fin.natAdd (q + q) l)).2) j + anchor := by
      funext j
      refine Fin.cases ?_ (fun l => ?_) j
      · simp only [Fin.cases_zero, zero_add]
      · rw [Fin.cases_succ, Fin.cases_succ, hE]
    simp only [physicalWeight, weight, hz, finiteVolumeJetBBFPositionWeight_translate]
  have htransport (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (z : Z) :
      (∑' v : {v : X // physicalProject v = E z}, planar h v.val) =
        ∑' v : {v : X // project v = z}, planar h v.val := by
    let F : {v : X // project v = z} ≃ {v : X // physicalProject v = E z} :=
      Equiv.subtypeEquivRight fun v =>
        ⟨fun hv => congrArg E hv, fun hv => E.injective hv⟩
    exact (F.tsum_eq (fun v => planar h v.val)).symm
  have hsumShift (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
      (∑ z, physicalWeight z *
        ‖physicalTorus h z - ∑' v : {v : X // physicalProject v = z}, planar h v.val‖) =
        ∑ z, weight z * ‖torus h z - ∑' v : {v : X // project v = z}, planar h v.val‖ := by
    rw [← E.sum_comp]
    exact Finset.sum_congr rfl fun z _ => by rw [hshiftW, hshiftT, htransport]
  simp only [hsumShift]
  exact hbound.trans (by simpa only [hnormWeighted] using hmass)

end TiltedIsing.Impl.Transfer
