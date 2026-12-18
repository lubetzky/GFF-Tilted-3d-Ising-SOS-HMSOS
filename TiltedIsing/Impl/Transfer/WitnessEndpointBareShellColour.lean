-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareShellComparison
import TiltedIsing.Impl.Transfer.WitnessMarkedExpansion
import Mathlib.Tactic

/-! # Degree-resolved winding estimate for the first-integrated insertion -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge MeasureTheory
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The homogeneous part of the spatial polynomial representing the insertion. -/
@[expose] noncomputable def witnessInsertionDegreePart {d : ℕ} (Y : Algebra d)
    (m : ℕ) : Algebra d :=
  ∑ U : Finset (Fin (2 * d)),
    (if U.card = m then (monomialBasis d).coord U Y else 0) • monomialBasis d U

theorem witnessInsertionDegreePart_coord {d : ℕ} (Y : Algebra d) (m : ℕ)
    (U : Finset (Fin (2 * d))) :
    (monomialBasis d).coord U (witnessInsertionDegreePart Y m) =
      if U.card = m then (monomialBasis d).coord U Y else 0 :=
  coord_sum_smul_monomial _ _

/-- Every nonempty monomial contributes to exactly one marked degree.
The initial scalar and the positive-degree budgets together give the
anchored norm in eq. (5.60) [`eq:single-insertion-norm`]. -/
theorem witnessInsertionDegreePart_norm_sum {T : RGTorusShape} {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (a c : ℝ) (x : QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra d) :
    ‖(monomialBasis d).coord ∅ Y‖ + ∑ l : Fin (2 * d),
      singleInsertionNorm out a c x (witnessInsertionDegreePart Y (l.val + 1)) =
        singleInsertionNorm out a c x Y := by
  have hscalar (l : Fin (2 * d)) :
      (monomialBasis d).coord ∅ (witnessInsertionDegreePart Y (l.val + 1)) = 0 := by
    rw [witnessInsertionDegreePart_coord, ite_eq_right (by simp)]
  unfold singleInsertionNorm
  simp only [hscalar, witnessInsertionDegreePart_coord, norm_zero, zero_add]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro U hU
  have hm : 0 < U.card := Finset.card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hU))
  let l : Fin (2 * d) := ⟨U.card - 1, by
    have h := Finset.card_le_univ U
    simp only [Fintype.card_fin] at h
    omega⟩
  have hl : l.val + 1 = U.card := by dsimp [l]; omega
  rw [Finset.sum_eq_single l]
  · rw [hl, ite_eq_left rfl]
  · intro j _ hj
    rw [ite_eq_right (fun h => hj (Fin.ext (by omega))), norm_zero, zero_mul, zero_mul]
  · simp

/-- The part of the spatial insertion in one complete degree and one
ordered colour sector. The order is that of the spatial monomial basis. -/
@[expose] noncomputable def witnessInsertionColourPart {T : RGTorusShape} {d m : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra d)
    (color : Fin m → Bool) : Algebra d :=
  ∑ U : Finset (Fin (2 * d)),
    (if h : U.card = m then
      if (fun j => (out (U.orderIsoOfFin h j).val).2) = color then
        (monomialBasis d).coord U Y else 0
    else 0) • monomialBasis d U

private theorem witnessInsertionColourPart_coord {T : RGTorusShape} {d m : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra d)
    (color : Fin m → Bool) (U : Finset (Fin (2 * d))) :
    (monomialBasis d).coord U (witnessInsertionColourPart out Y color) =
      if h : U.card = m then
        if (fun j => (out (U.orderIsoOfFin h j).val).2) = color then
          (monomialBasis d).coord U Y else 0
      else 0 :=
  coord_sum_smul_monomial _ _

/-- The marked degree norm is the sum of its ordered colour budgets. -/
theorem witnessInsertionColourPart_norm_sum {T : RGTorusShape} {d m : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (a c : ℝ) (x : QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra d) :
    (∑ color : Fin m → Bool, singleInsertionNorm out a c x
      (witnessInsertionColourPart out Y color)) =
      singleInsertionNorm out a c x (witnessInsertionDegreePart Y m) := by
  have hcoord (U : Finset (Fin (2 * d))) :
      (∑ color : Fin m → Bool,
        ‖(monomialBasis d).coord U (witnessInsertionColourPart out Y color)‖) =
        ‖(monomialBasis d).coord U (witnessInsertionDegreePart Y m)‖ := by
    simp only [witnessInsertionColourPart_coord, witnessInsertionDegreePart_coord]
    by_cases h : U.card = m
    · simp only [h, dite_true, ite_true, apply_ite (fun z : ℂ => ‖z‖), norm_zero]
      let expected : Fin m → Bool := fun j => (out (U.orderIsoOfFin h j).val).2
      change (∑ color : Fin m → Bool,
        if expected = color then ‖(monomialBasis d).coord U Y‖ else 0) = _
      rw [Finset.sum_eq_single expected]
      · simp
      · intro color _ hne
        exact ite_eq_right (Ne.symm hne)
      · simp
    · simp [h]
  unfold singleInsertionNorm
  rw [Finset.sum_add_distrib, hcoord, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun U _ => by
    simp_rw [← Finset.sum_mul]
    rw [hcoord]

/-- Restricting the spatial insertion to an ordered colour sector gives
the corresponding mask on its physical BBF row. -/
theorem witnessBareSiteCoefficient_fibre_colourPart
    {T : RGTorusShape} {d m : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra d)
    (hm : 0 < m) (heven : Even m) (color : Fin m → Bool)
    (z : Fin m → JetLeg × Q[torusFirstStepModePeriodLattice T]) :
    (∑ i : WitnessBareSiteWords d, if witnessBareSiteWord out i = List.ofFn z then
      witnessBareSiteCoefficient y (1 / Real.sqrt cut.cutoff.d.1)
        (Real.sqrt cut.cutoff.d.1) out (witnessInsertionColourPart out Y color) i else 0) =
    if (fun j => decide ((z j).1.1.val % 2 = 0)) = color then
      ∑ i : WitnessBareSiteWords d, if witnessBareSiteWord out i = List.ofFn z then
        witnessBareSiteCoefficient y (1 / Real.sqrt cut.cutoff.d.1)
          (Real.sqrt cut.cutoff.d.1) out Y i else 0
    else 0 := by
  rw [witnessBareSiteCoefficient_fibre_eq_anchoredCoefficient y cut out _ m hm heven,
    witnessBareSiteCoefficient_fibre_eq_anchoredCoefficient y cut out Y m hm heven]
  have hparity (b : Bool) (w : Fin 2) :
      decide ((if b then jetBlackLabel w else jetWhiteLabel w).val % 2 = 0) = b := by
    cases b <;> simp [jetBlackLabel, jetWhiteLabel]
  by_cases hc : (fun j => decide ((z j).1.1.val % 2 = 0)) = color
  · rw [ite_eq_left hc]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with hw
    · rw [witnessInsertionColourPart_coord, dite_eq_left i.1.property]
      congr 1
      rw [ite_eq_left]
      rw [← hc, ← hw]
      funext j
      exact (hparity _ _).symm
    · rfl
  · rw [ite_eq_right hc]
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with hw
    · rw [witnessInsertionColourPart_coord, dite_eq_left i.1.property]
      have ht :
          (fun j => (out (i.1.val.orderIsoOfFin i.1.property j).val).2) =
            (fun j => decide ((z j).1.1.val % 2 = 0)) := by
        rw [← hw]
        funext j
        exact (hparity _ _).symm
      rw [ht, ite_eq_right hc, mul_zero]
    · rfl

/-- Restriction to ordered colour sectors preserves the equal-degree condition. -/
theorem witnessInsertionColourPart_balanced {T : RGTorusShape} {sites m : ℕ}
    (out : Fin (2 * sites) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra sites)
    (hY : SpatialKernelColourBalanced out Y) (color : Fin m → Bool) :
    SpatialKernelColourBalanced out (witnessInsertionColourPart out Y color) := by
  intro U hU
  apply hY U
  intro hz
  apply hU
  rw [witnessInsertionColourPart_coord]
  split_ifs <;> simp [hz]

set_option backward.isDefEq.respectTransparency false in
/-- In the signed winding comparison for an occurrence family of the actual
first-integrated insertion, the physical marked row has the prescribed
ordered colour mask. Its winding estimate charges only that degree and
colour sector of the anchored norm (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareShell_signedComparison_le_of_colourNorm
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
        let color : Fin m → Bool := col root ∘ (finCongr (hlen root))
        let Broot := singleInsertionNorm out α₀ c₀ xQ (witnessInsertionColourPart out Y color) / (s ^ 2 * cMark ^ m)
        let marked := witnessEndpointBareCenteredRow y cut out grid p
            (witnessInsertionColourPart out Y color)
            (witnessInsertionColourPart_balanced out Y hY color) xQ x₀ hx₀ lift hlift α₀ c₀ cMark κ cap s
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
          if (fun l => decide ((z ((a.words root).get l)).1.1.val % 2 = 0)) = color then
            ∑ j : WitnessBareSiteWords sites,
              if witnessBareSiteWord out j = List.ofFn (fun l => z ((a.words root).get l)) then
                witnessBareSiteCoefficient y (1 / Real.sqrt cut.cutoff.d.1)
                  (Real.sqrt cut.cutoff.d.1) out Y j else 0
          else 0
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
  obtain ⟨K, c, hK, hc, hcle, hcomp⟩ :=
    witnessEndpoint_bareShell_signedComparison_le_of_insertionNorm
      D κ b cstar hκ hb hb₁ hcstar cap hcap
  refine ⟨K, c, hK, hc, hcle, ?_⟩
  intro T Γ P N hN hshape p θ hθ τ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ hΛ hsum hline r q n a root pivot degree hlen heven col
    ρ hρ bulk hbulk sites d y cut out grid Y hY xQ x₀ hx₀ lift hlift α₀ c₀ cMark hcMark hcm ha
    hsize hroot hfinite m origin color Broot marked
  let Yₘ := witnessInsertionColourPart out Y color
  have hYₘ := witnessInsertionColourPart_balanced out Y hY color
  have hmpos : 0 < m := by
    change 0 < (a.words root).length
    rw [hlen]
    omega
  have hbound := hcomp T P N hN hshape θ hθ k c₁ cΓ cGram g hm hg hcost
    hstop A B hJ hA hB Λ hΛ hsum hline a root pivot degree hlen heven col ρ hρ bulk hbulk
    y cut out grid Yₘ hYₘ xQ x₀ hx₀ lift hlift α₀ c₀ cMark hcMark hcm ha hsize hroot hfinite
  have hrow (z : Fin m → JetLeg × Q[Γ]) :=
    witnessBareSiteCoefficient_fibre_colourPart y cut out Y hmpos hroot color z
  have hskip (i : Fin (r + 1)) (x y z : ℂ) :
      (if i = root then x else if i = root then y else z) =
        (if i = root then x else z) := by split_ifs <;> rfl
  simpa only [Yₘ, hrow, hskip] using hbound

/-- At fixed complete degrees and external selection, the compatible colour
patterns charge the marked degree once, together with the ordinary unmasked
bulk masses. Each root factor is the one in the signed comparison after
transporting along the occurrence length equality. -/
theorem witnessEndpoint_bareShell_colourBudgets_le
    {T : RGTorusShape} {sites r : ℕ} {p : Fin 2 → ℝ × ℝ}
    (out : Fin (2 * sites) → QuotientHexVertex (rgPeriodLattice T.basis))
    (Y : Algebra sites) (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (α₀ c₀ cMark κ ρ s : ℝ) (hc₀ : 0 ≤ c₀) (hcMark : 0 < cMark)
    (hρ : 0 < ρ) (hs : 0 < s)
    (degree : Fin (r + 1) → ℕ) (root : Fin (r + 1))
    (V : Fin (r + 1) → JetKernel p) (hV : ∀ i, i ≠ root → (V i).FiniteAt κ ρ s)
    (B : Finset ((i : Fin (r + 1)) → Fin (degree i + 2) → Bool)) :
    let m := degree root + 2
    let R (color : Fin m → Bool) :=
      singleInsertionNorm out α₀ c₀ x (witnessInsertionColourPart out Y color) /
        (s ^ 2 * cMark ^ m)
    let E (i : Fin (r + 1)) :=
      ρ ^ (degree i + 2) * s ^ (((degree i + 2 : ℕ) : ℝ) / 2 - 2)
    let M (i : Fin (r + 1)) (col : Fin (degree i + 2) → Bool) :=
      E i * ((V i).maskedDegreeNorm κ s (degree i) (jetKernelOneStepWordColorMask col)).toReal
    (∑ col ∈ B, R (col root) * ∏ i ∈ Finset.univ.erase root, M i (col i)) ≤
      (singleInsertionNorm out α₀ c₀ x (witnessInsertionDegreePart Y m) /
        (s ^ 2 * cMark ^ m)) *
        ∏ i ∈ Finset.univ.erase root, E i * ((V i).degreeNorm κ s (degree i)).toReal := by
  intro m R E M
  let P (i : Fin (r + 1)) (col : Fin (degree i + 2) → Bool) :=
    if h : i = root then R (col ∘ finCongr (congrArg (fun i => degree i + 2) h.symm))
    else M i col
  have hpr (col : Fin m → Bool) : P root col = R col := by simp [P]
  have hR (col : Fin m → Bool) : 0 ≤ R col := by
    apply div_nonneg _ (by positivity)
    unfold singleInsertionNorm
    positivity
  have hM (i : Fin (r + 1)) (col : Fin (degree i + 2) → Bool) : 0 ≤ M i col :=
    mul_nonneg (by dsimp only [E]; positivity) ENNReal.toReal_nonneg
  have hprod (col : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool) :
      (∏ i, P i (col i)) = R (col root) * ∏ i ∈ Finset.univ.erase root, M i (col i) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => P i (col i)) (Finset.mem_univ root)]
    rw [hpr]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    exact dite_eq_right (Finset.ne_of_mem_erase hi)
  have hroot :
      (∑ col : Fin m → Bool, R col) =
        singleInsertionNorm out α₀ c₀ x (witnessInsertionDegreePart Y m) /
          (s ^ 2 * cMark ^ m) := by
    dsimp only [R]
    rw [← Finset.sum_div, witnessInsertionColourPart_norm_sum]
  calc
    _ ≤ ∑ col, R (col root) * ∏ i ∈ Finset.univ.erase root, M i (col i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
        (fun col _ _ => mul_nonneg (hR _) (Finset.prod_nonneg fun i _ => hM i _))
    _ = ∏ i, ∑ col, P i col := by
      simp_rw [← hprod]
      exact (Fintype.prod_sum P).symm
    _ = _ := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => ∑ col, P i col) (Finset.mem_univ root)]
      simp only [hpr]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      simp only [P, dite_eq_right (Finset.ne_of_mem_erase hi), M, ← Finset.mul_sum,
        (hV i (Finset.ne_of_mem_erase hi)).sum_wordColorMask_toReal hρ hs]

end TiltedIsing.Impl.Transfer
