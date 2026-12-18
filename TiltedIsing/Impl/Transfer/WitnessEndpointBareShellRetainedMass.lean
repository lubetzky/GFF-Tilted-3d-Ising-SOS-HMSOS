-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareShellSelected
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedChartCount
import Mathlib.Tactic

/-! # The signed winding comparison summed over actual retained selections -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge MeasureTheory
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The planar selected contraction lifted to the torus of the bare shell,
in the unit contraction normalization
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
@[expose] noncomputable def witnessEndpointBareShellLiftedContraction
    {T : RGTorusShape} {p : Fin 2 → ℝ × ℝ} {r : ℕ}
    (a : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.family.words i).length)
    (θ : AddChar (ℤ × ℤ) ℂ)
    (ρ s : ℝ) (x₀ : HexCoord)
    (bulk : Fin (r + 1) → JetKernel p)
    (marked : (Fin (a.family.words root).length → JetLeg) →
      (Fin (a.family.words root).length → ℤ × ℤ) → ℂ)
    (G₀ : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (α : Fin a.external → JetLeg) (x : Fin a.external → Q[torusFirstStepModePeriodLattice T]) : ℂ :=
  let Γ := torusFirstStepModePeriodLattice T
  let q := a.pairs
  let n := a.external
  let origin := -torusFirstStepModeCoordinates x₀
  let V (i : Fin (r + 1)) :
      (Fin (a.family.words i).length → JetLeg) → (Fin (a.family.words i).length → ℤ × ℤ) → ℂ :=
    if hi : i = root then hi.symm ▸ marked else
      fun α x => witnessLastModeLiftedVacuumRow (bulk i) θ ρ s (a.degree i) (a.color i)
        (α ∘ (finCongr (a.length i)).symm) (x ∘ (finCongr (a.length i)).symm)
  let X := Σ _ : ℤ × ℤ, {z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) //
    (z ((a.family.words root).get (pivot root))).2 = 0}
  let word (z : X) := fun j => ((z.2.val j).1, (z.2.val j).2 + z.1)
  let proj := fun l : JetLeg × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ]))
  let Z := Fin (q + q + n) → JetLeg × Q[Γ]
  let project (z : X) : Z := proj ∘ word z
  let C₀ (z : X) := jetKernelOneStepCovariance G₀ (fun j => word z (Fin.castAdd n j))
  let I (h : JetKernelOneStepWickHistories a.family.blackVertex a.family.whiteVertex)
    (M : Matrix (Fin q) (Fin q) ℂ) :=
    ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix h.1.val a.family.blackVertex a.family.whiteVertex M t h.2.val).det
  let planar (h : JetKernelOneStepWickHistories a.family.blackVertex a.family.whiteVertex) (z : X) :=
    jetKernelOneStepInputProduct a.family V (word z) *
      (contractionCovarianceProduct (C₀ z) h.2.val * I h (C₀ z))
  let anchor := (origin : Q[Γ])
  let physicalProject (v : X) : Z := fun j => ((project v j).1, (project v j).2 + anchor)
  witnessEndpointBareShellPeriodizedCoefficient a.family physicalProject planar α x

/-- The signed difference between the physical selected coefficient and
its periodized planar coefficient in the outgoing field units. -/
@[expose] noncomputable def witnessEndpointBareShellDifferenceCoefficient
    {T : RGTorusShape} {p : Fin 2 → ℝ × ℝ} {r sites : ℕ}
    (a : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.family.words i).length)
    (θ : AddChar (ℤ × ℤ) ℂ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s cGram : ℝ)
    (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * sites) → QuotientHexVertex (rgPeriodLattice T.basis))
    (Y : Algebra sites) (x₀ : HexCoord)
    (bulk : Fin (r + 1) → JetKernel p)
    (u : Fin (r + 1) → FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (marked : (Fin (a.family.words root).length → JetLeg) →
      (Fin (a.family.words root).length → ℤ × ℤ) → ℂ)
    (G₀ : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (J : JetLeg × Q[torusFirstStepModePeriodLattice T] →
      JetLeg × Q[torusFirstStepModePeriodLattice T] → ℂ)
    (α : Fin a.external → JetLeg) (x : Fin a.external → Q[torusFirstStepModePeriodLattice T]) : ℂ :=
  let Γ := torusFirstStepModePeriodLattice T
  let q := a.pairs
  let n := a.external
  let markScale := ρ ^ (a.degree root + 2) * (Real.sqrt s) ^ (a.degree root + 2)
  let Kq (i : Fin (r + 1)) (α : Fin (a.family.words i).length → JetLeg)
      (x : Fin (a.family.words i).length → Q[Γ]) :=
    if i = root then
      if (fun l => decide ((α l).1.val % 2 = 0)) =
          a.color i ∘ finCongr (a.length i) then
        ∑ j : WitnessBareSiteWords sites,
          if witnessBareSiteWord out j = List.ofFn (fun l => (α l, x l)) then
            witnessBareSiteCoefficient y (1 / Real.sqrt cut.cutoff.d.1)
              (Real.sqrt cut.cutoff.d.1) out Y j else 0
      else 0
    else ((a.degree i + 2).factorial : ℂ)⁻¹ * a.quotientInput Γ τ κ s u i α x
  let F (α : Fin n → JetLeg) :=
    (∏ i, ((ρ ^ (a.degree i + 2) * (Real.sqrt s) ^ (a.degree i + 2) : ℝ) : ℂ)) *
      (((cGram * s : ℝ) : ℂ)⁻¹) ^ q * (s : ℂ) ^ jetWordOrder α
  let Cq (α : Fin n → JetLeg) (x : Fin n → Q[Γ]) :=
    jetKernelOneStepContraction a.family J Kq α x -
      witnessEndpointBareShellLiftedContraction (T := T) a root pivot θ ρ s x₀ bulk marked G₀ α x
  (F α)⁻¹ * ((markScale : ℂ) * Cq α x)

/-- The dimensionless half-scale mass of the winding difference for a
single ordered selection of the physical bare insertion. -/
@[expose] noncomputable def witnessEndpointBareShellRetainedMass
    {T : RGTorusShape} {p : Fin 2 → ℝ × ℝ} {r sites : ℕ}
    (a : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.family.words i).length)
    (θ : AddChar (ℤ × ℤ) ℂ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s cGram : ℝ) (ζ : ℂ)
    (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * sites) → QuotientHexVertex (rgPeriodLattice T.basis))
    (Y : Algebra sites) (x₀ : HexCoord)
    (bulk : Fin (r + 1) → JetKernel p)
    (u : Fin (r + 1) → FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (marked : (Fin (a.family.words root).length → JetLeg) →
      (Fin (a.family.words root).length → ℤ × ℤ) → ℂ)
    (G₀ : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (J : JetLeg × Q[torusFirstStepModePeriodLattice T] →
      JetLeg × Q[torusFirstStepModePeriodLattice T] → ℂ) : ℝ :=
  let Γ := torusFirstStepModePeriodLattice T
  let n := a.external
  let anchor := ((-torusFirstStepModeCoordinates x₀ : HexCoord) : Q[Γ])
  let A (α : Fin n → JetLeg) :=
    (ρ ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2) *
      ‖ζ⁻¹ ^ (n / 2)‖ * ‖((r + 1).factorial : ℂ)⁻¹‖) * (s / 2) ^ jetWordOrder α
  let Wq (x : Fin n → Q[Γ]) := finiteVolumeJetBBFPositionWeight Γ κ (s / 2) (Fin.cases anchor x)
  ∑ α : Fin n → JetLeg, ∑ x : Fin n → Q[Γ],
    A α * Wq x * ‖witnessEndpointBareShellDifferenceCoefficient a root pivot θ τ κ ρ s cGram
      y cut out Y x₀ bulk u marked G₀ J α x‖

theorem witnessEndpointBareShellRetainedMass_nonneg
    {T : RGTorusShape} {p : Fin 2 → ℝ × ℝ} {r sites : ℕ}
    (a : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.family.words i).length)
    (θ : AddChar (ℤ × ℤ) ℂ) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s cGram : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (ζ : ℂ)
    (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * sites) → QuotientHexVertex (rgPeriodLattice T.basis))
    (Y : Algebra sites) (x₀ : HexCoord)
    (bulk : Fin (r + 1) → JetKernel p)
    (u : Fin (r + 1) → FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (marked : (Fin (a.family.words root).length → JetLeg) →
      (Fin (a.family.words root).length → ℤ × ℤ) → ℂ)
    (G₀ : JetLeg × (ℤ × ℤ) → JetLeg × (ℤ × ℤ) → ℂ)
    (J : JetLeg × Q[torusFirstStepModePeriodLattice T] →
      JetLeg × Q[torusFirstStepModePeriodLattice T] → ℂ) :
    0 ≤ witnessEndpointBareShellRetainedMass a root pivot θ τ κ ρ s cGram ζ
      y cut out Y x₀ bulk u marked G₀ J := by
  unfold witnessEndpointBareShellRetainedMass finiteVolumeJetBBFPositionWeight
  positivity

set_option backward.isDefEq.respectTransparency false in
/-- Sum all retained and colour selections of the actual insertion at
one shell and fixed complete degrees. The planar row depends only on
the marked degree, ordered colour and distinguished source
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareShell_retainedMass_le_of_anchoredNorm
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
        ∀ {r : ℕ} (degrees : Fin (r + 1) → ℕ) (root : Fin (r + 1))
          (ρ : ℝ) (hρ : 0 < ρ)
          (bulk : Fin (r + 1) → JetKernel p)
          (hbulk : ∀ i, i ≠ root → (bulk i).FiniteAt (κ + c) ρ s),
        ∀ {sites d : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
          (out : Fin (2 * sites) → QuotientHexVertex (rgPeriodLattice T.basis))
          (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
          (Y : Algebra sites) (hY : SpatialKernelColourBalanced out Y)
          (xQ : QuotientHexVertex (rgPeriodLattice T.basis)) (x₀ : HexCoord)
          (hx₀ : (x₀ : HexCoord ⧸ rgPeriodLattice T.basis) = xQ.1)
          (lift : Fin (2 * sites) → HexCoord)
          (hlift : ∀ j, (lift j : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1)
          (α₀ c₀ cMark : ℝ) (hc₀ : 0 ≤ c₀) (hcMark : 0 < cMark) (hcm : 2 * cMark ≤ c₀)
          (ha : (2 * κ + cap) * Real.sqrt s ≤ α₀)
          (hsize : degrees root + 2 ≤ 2 * sites)
          (hfinite : ∀ i, (bulk i).FiniteAt κ ρ s),
        let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
          (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
        let phase := fun (l : ℕ) (α : Fin (l + 2) → JetLeg) (j : Fin (l + 1)) =>
          (χ (α j.succ)).compAddMonoidHom Γ.subtype
        ∀ (hs : 0 < s) (hphase : ∀ l α j γ, ‖phase l α j γ‖ = 1),
        let u := fun i => (bulk i).periodizedChart Γ phase hphase κ ρ s hκ.le hρ hs (hfinite i)
        let G₀ := fun l m : JetLeg × (ℤ × ℤ) =>
          let v := l.2 - m.2
          τ (infraredLabelFlavor l.1.1) v *
            jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l.1, v) (m.1, 0)
        ∀ (ζ : ℂ), ζ ≠ 0 → 0 < cGram →
        let F := jetKernelOneStepRetainedBox degrees
        let mass (e : {e // e ∈ F})
            (S : JetKernelOneStepSelections (fun i => degrees i + 2) e.val)
            (col : JetKernelOneStepColorFiber degrees e.val S) :=
          let a := jetKernelOneStepDatumOfFiber (by omega) degrees e.val S col
          let pivot (i : Fin (r + 1)) : Fin (a.family.words i).length :=
            ⟨0, by rw [a.length]; omega⟩
          let color := a.color root ∘ finCongr (a.length root)
          let marked := witnessEndpointBareCenteredRow y cut out grid p
            (witnessInsertionColourPart out Y color) (witnessInsertionColourPart_balanced out Y hY color)
            xQ x₀ hx₀ lift hlift α₀ c₀ cMark κ cap s
            hcMark hcm hκ.le hcap.le hs ha (a.family.words root).length
            (by rw [a.length]; omega) ((a.length root).trans_le hsize) ((a.length root).symm ▸ a.even root)
          witnessEndpointBareShellRetainedMass a root pivot θ τ κ ρ s cGram ζ
            y cut out Y x₀ bulk u marked G₀ J
        let αcost := (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
        let δcost := (5 / 4 : ℝ) * (Real.sqrt cGram / ρ)
        let W := max (250 * (K * c₁ / cGram)) 2 *
          Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))
        (∑ e, ∑ S, ∑ col, mass e S col) ≤
          W * (jetKernelOneStepCountedBranching (fun i => degrees i + 2) αcost δcost Λ *
            (((ρ ^ (degrees root + 2) * (Real.sqrt s) ^ (degrees root + 2)) *
                (singleInsertionNorm out α₀ c₀ xQ (witnessInsertionDegreePart Y (degrees root + 2)) /
                  (s ^ 2 * cMark ^ (degrees root + 2)))) *
              ∏ i ∈ Finset.univ.erase root, finiteVolumeBBFBulkDegreeMass (bulk i) (κ + c) ρ s (degrees i))) := by
  obtain ⟨K, c, hK, hc, hcle, hselected⟩ :=
    witnessEndpoint_bareShell_signedSelected_le_of_colourNorm D κ b cstar hκ hb hb₁ hcstar cap hcap
  refine ⟨K, c, hK, hc, hcle, ?_⟩
  intro T Γ P N hN hshape p θ hθ τ k c₁ cΓ cGram g hm hg hcost hstop
    H hnorm hinner A B s J hJ hA hB G Λ hΛ hsum hline r degrees root ρ hρ bulk hbulk
    sites d y cut out grid Y hY xQ x₀ hx₀ lift hlift α₀ c₀ cMark hc₀ hcMark hcm ha
    hsize hfinite χ phase hs hphase u G₀ ζ hζ hGram F mass αcost δcost W
  have hW : 0 ≤ W := mul_nonneg (zero_le_two.trans (le_max_right _ _)) (Real.exp_pos _).le
  have h := witnessEndpoint_bareShell_selection_le_of_selectedBounds out Y xQ
    α₀ c₀ cMark (κ + c) ρ s hc₀ hcMark hρ hs degrees root bulk hbulk W αcost δcost Λ
    hW (by dsimp [αcost]; positivity) (by dsimp [δcost]; positivity) hΛ mass
    (fun e S col => by
      dsimp only [mass]
      exact witnessEndpointBareShellRetainedMass_nonneg _ _ _ θ τ κ ρ s cGram hρ hs ζ
        y cut out Y x₀ bulk u _ G₀ J)
    (fun e S col => by
      let a := jetKernelOneStepDatumOfFiber (by omega) degrees e.val S col
      let pivot (i : Fin (r + 1)) : Fin (a.family.words i).length := ⟨0, by rw [a.length]; omega⟩
      exact hselected T P N hN hshape θ hθ k c₁ cΓ cGram g hm hg hcost hstop A B
        hJ hA hB Λ hΛ hsum hline a root pivot ρ hρ bulk hbulk
        y cut out grid Y hY xQ x₀ hx₀ lift hlift α₀ c₀ cMark hcMark hcm ha hsize hfinite
        hs hphase ζ hζ hGram)
  refine h.trans_eq ?_
  congr 3
  apply Finset.prod_congr rfl
  intro i _
  unfold finiteVolumeBBFBulkDegreeMass
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  push_cast
  rfl

/-- A physical marked word of length greater than the site algebra's
number of generators has zero ordered coefficient. -/
theorem witnessEndpoint_bareShell_markedFibre_eq_zero_of_large_degree
    {T : RGTorusShape} {sites m : ℕ}
    (out : Fin (2 * sites) → QuotientHexVertex (rgPeriodLattice T.basis))
    (Y : Algebra sites) (y : Fin 3 → ℂ) (rB rW : ℝ) (hm : 2 * sites < m)
    (z : Fin m → JetLeg × Q[torusFirstStepModePeriodLattice T]) :
    (∑ i : WitnessBareSiteWords sites, if witnessBareSiteWord out i = List.ofFn z then
      witnessBareSiteCoefficient y rB rW out Y i else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  refine ite_eq_right fun h => ?_
  have hlen := congrArg List.length h
  unfold witnessBareSiteWord at hlen
  split_ifs at hlen
  · simp only [List.length_ofFn] at hlen
    have hcard : i.1.card ≤ 2 * sites := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ i.1
    omega
  · simp only [List.length_nil, List.length_ofFn] at hlen
    omega

/-- Written on the degree index used by the bulk jets, the marked
degree mass has a finite support and total at most the anchored norm
times the shell normalization. -/
theorem witnessEndpoint_bareShell_markedDegreeMass_summable
    {T : RGTorusShape} {sites : ℕ}
    (out : Fin (2 * sites) → QuotientHexVertex (rgPeriodLattice T.basis))
    (Y : Algebra sites) (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (α₀ c₀ cMark ρ s : ℝ) (hc₀ : 0 ≤ c₀) (hcMark : 0 < cMark)
    (hρ : 0 ≤ ρ) (hs : 0 < s) (hscale : ρ * Real.sqrt s ≤ cMark) :
    let mass (m : ℕ) :=
      (ρ ^ m * (Real.sqrt s) ^ m) *
        (singleInsertionNorm out α₀ c₀ x (witnessInsertionDegreePart Y m) / (s ^ 2 * cMark ^ m))
    let markedMass (d : ℕ) := if d + 2 ≤ 2 * sites then mass (d + 2) else 0
    Summable markedMass ∧ (∑' d, markedMass d) ≤ singleInsertionNorm out α₀ c₀ x Y / s ^ 2 := by
  intro mass markedMass
  let F := Finset.range (2 * sites - 1)
  have hF (d : ℕ) : d ∈ F ↔ d + 2 ≤ 2 * sites := by
    simp only [F, Finset.mem_range]
    omega
  have hzero (d : ℕ) (hd : d ∉ F) : markedMass d = 0 :=
    ite_eq_right (mt (hF d).mpr hd)
  refine ⟨summable_of_ne_finset_zero (s := F) hzero, ?_⟩
  rw [tsum_eq_sum hzero]
  have hnonneg (m : ℕ) : 0 ≤ mass m := by
    unfold mass singleInsertionNorm
    positivity
  calc
    _ = ∑ d ∈ F, mass (d + 2) :=
      Finset.sum_congr rfl fun d hd => ite_eq_left ((hF d).mp hd)
    _ ≤ ∑ j ∈ Finset.range (2 * sites), mass (j + 1) := by
      apply Finset.sum_le_sum_of_injOn (fun i : ℕ => i + 1)
      · intro i _ j _ hij
        exact Nat.add_right_cancel hij
      · intro j hj
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj
        have hh := (hF d).mp hd
        rw [Finset.mem_range]
        omega
      · exact fun _ _ => le_rfl
      · exact fun j _ _ => hnonneg (j + 1)
    _ = ∑ l : Fin (2 * sites), mass (l.val + 1) := (Fin.sum_univ_eq_sum_range _ _).symm
    _ ≤ _ := witnessEndpoint_bareShell_markedDegreeSum_le out Y x
      α₀ c₀ cMark ρ s hc₀ hcMark hρ hs hscale

end TiltedIsing.Impl.Transfer
