-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellWindingLineCosts
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedLiftCoordinates
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellSourceImageReadout
import Mathlib.Tactic

/-! # The two winding masses in absolute occurrence coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory
open scoped InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The principal cofactor error after summing the absolute input
anchors of a signed selected history. Each child is at its original
absolute position, including the ordinary inputs. The quotient output
weight is controlled by the weight of the same absolute retained slots.
The pin and integrated costs stay separate, including for an empty retained word (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_principalLiftPositions_le_of_separateLineBudgets
    (κ Lmax b lo : ℝ) (hκ : 0 < κ) (hInv : 1 ≤ Lmax)
    (hb : 0 < b) (hb₁ : b ≤ 1) (hlo : 0 < lo) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c ≤ κ ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ Lmax →
    ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
      (N : ℝ), 0 < N →
      (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
    ∀ (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ), (∀ w z, ‖τ w z‖ = 1) →
    ∀ (k : ℕ) (c₁ cΓ cGram point : ℝ) (g : Fin 2 → (ℝ × ℝ) → ℂ),
      ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
      SourceRGShellBounds D k κ c₁ cΓ g →
      SourceRGShellBounds D k (κ + c) c₁ cΓ g →
      0 < cGram → cΓ ≤ cGram → 0 < point →
      lo ≤ N * infraredScale D.shell k →
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (A B : JetLeg × Q[Γ] → H),
    let s := infraredScale D.shell k
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l v, J l v = ⟪A l, B v⟫_ℂ) → (∀ l, ‖A l‖ ≤ 1) → (∀ v, ‖B v‖ ≤ 1) →
    let G := fun l v : JetLeg × (ℤ × ℤ) =>
      τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l v
    (∀ l v x, ‖G (l, x) (v, 0)‖ * jetKernelOneStepLineWeight (κ + c) s x ≤ point) →
    ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
      (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (pins : Finset (Fin (r + 1))) (root : Fin (r + 1)), root ∈ pins →
    ∀ (α : Fin (q + q + n) → JetLeg) (y : Fin (q + q + n) → ℤ × ℤ)
      (m : Fin (r + 1) → ℕ) (src : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
      (U S : (i : Fin (r + 1)) → (Fin (a.words i).length → ℤ × ℤ) → ℂ)
      (coeff : ℂ) (ordinary : ℝ), 0 ≤ ordinary →
    ∀ (profile : pins → (ℤ × ℤ) → ℝ), (∀ v x, 0 ≤ profile v x) →
      (∀ v, Summable (profile v)) →
    let X := Fin (r + 1) → ℤ × ℤ
    let lifted (x : X) (j : Fin (q + q + n)) := x (a.owner j) + y j
    let child (x : X) (i : Fin (r + 1)) :=
      Fin.append (src i) (fun j => lifted x ((a.words i).get j))
    let endpoint (x : X) := coeff * ∏ i,
      (if i ∈ pins then S i else U i) (fun j => lifted x ((a.words i).get j))
    (∀ x : X, ‖endpoint x‖ * (∏ i, jetPositionWeight (κ + c) s (child x i)) ≤
      ordinary * ∏ v : pins, profile v (x v.val)) →
    let output (x : X) (i : Fin n) := lifted x (Fin.natAdd (q + q) i)
    let C (x : X) := jetKernelOneStepCovariance J (fun i =>
      let j := Fin.castAdd n i
      (α j, (lifted x j : Q[Γ])))
    let C₀ (x : X) := jetKernelOneStepCovariance G (fun i =>
      let j := Fin.castAdd n i
      (α j, lifted x j))
    let I (M : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
    let row (x : X) := (4 / 5 : ℝ) ^ (q + q + n) *
      finiteVolumeJetBBFPositionWeight Γ κ s (fun i => (output x i : Q[Γ])) *
        ‖endpoint x * (contractionCovarianceProduct (C₀ x) h.2.val * (I (C x) - I (C₀ x)))‖
    Summable row ∧
      (s ^ 2) ^ r * (∑' x, row x) ≤
        (max (250 * (K * c₁ / cGram)) 2 *
          Real.exp (-c * Real.sqrt (s * (b * N / (4 * Real.sqrt 2))))) *
          ordinary * (∏ v, ∑' x, profile v x) * ((point ^ (pins.card - 1) * (c₁ / cGram) ^ (r - (pins.card - 1))) *
          (s ^ 2) ^ (pins.card - 1)) := by
  obtain ⟨K, c, hK, hc, hcκ, hResidual⟩ :=
    hmsosSampledShell_residualRows_le_of_separateLineBudgets κ Lmax b lo hκ hInv hb hb₁ hlo
  refine ⟨K, c, hK, hc, hcκ, ?_⟩
  intro D hD Γ _ P N hN hshape τ hτ k c₁ cΓ cGram point g hmargin hg hwide hcGram hcost hPoint
    hFloor H _ _ A B s J hGram hA hB G hpoint r q n a h pins root hroot α y m src U S coeff
    ordinary hOrdinary profile hProfile₀ hProfile X lifted child endpoint hCoeff output C C₀ I row
  have hout (x : X) (i : Fin n) : ∃ v j, output x i = child x v j := by
    let p : Fin (q + q + n) := Fin.natAdd (q + q) i
    refine ⟨a.owner p, Fin.natAdd (m (a.owner p)) (a.wordSlot p), ?_⟩
    dsimp only [child, output, p]
    rw [Fin.append_right, a.get_wordSlot]
  have hAbs := hResidual D hD Γ P N hN hshape τ hτ k c₁ cΓ cGram point g hmargin hg hwide
    hcGram hcost hPoint hFloor A B hGram hA hB hpoint a h pins root hroot α y m src output
    hout endpoint ordinary hOrdinary profile hProfile₀ hProfile hCoeff
  let R (x : X) := (4 / 5 : ℝ) ^ (q + q + n) * jetPositionWeight κ s (output x) *
    ‖endpoint x * (contractionCovarianceProduct (C₀ x) h.2.val * (I (C x) - I (C₀ x)))‖
  change Summable R ∧ _ at hAbs
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  have hle (x : X) : row x ≤ R x := by
    have hW : finiteVolumeJetBBFPositionWeight Γ κ s (fun i => (output x i : Q[Γ])) ≤
        jetPositionWeight κ s (output x) := by
      unfold finiteVolumeJetBBFPositionWeight jetPositionWeight
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left (finiteVolumeJetDiameter_le_lift Γ (output x)) hs)) hκ.le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by positivity)) (norm_nonneg _)
  have hS := hAbs.1.of_nonneg_of_le (fun x => by
    dsimp only [row, finiteVolumeJetBBFPositionWeight]
    positivity) hle
  exact ⟨hS, (mul_le_mul_of_nonneg_left (hS.tsum_le_tsum hle hAbs.1) (by positivity)).trans hAbs.2⟩

set_option backward.isDefEq.respectTransparency false in
/-- Apply the pinned-anchor estimate to the nonprincipal part of the
signed common-lift channel. The original occurrence coefficient is
evaluated before the periods at marked vertices are added. The
contraction lines use those periods, the residual determinant uses
the quotient, and the outgoing norm uses the retained quotient slots.
The separate point and integrated costs also apply to a vacuum channel (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_longLiftPositions_le_of_separateLineBudgets
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (P : InfraredTorusPeriodBasis Γ)
    {b N κ c : ℝ} (hb : 0 ≤ b) (hN : 0 ≤ N) (hκ : 0 ≤ κ) (hc : 0 ≤ c)
    (hshape : ∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u))
    (D : AdaptedInfraredCutoffData) (k : ℕ) (c₁ cΓ cGram point : ℝ) (hcGram : 0 < cGram)
    (hPoint : 0 < point)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (hg : SourceRGShellBounds D k c c₁ cΓ g)
    (hwide : SourceRGShellBounds D k (κ + c) c₁ cΓ g)
    (hpoint : ∀ l m q, hmsosSampledShell_unitImageEnvelope Γ g
      (infraredScale D.shell k) cGram c l m q *
        finiteVolumeJetBBFLineWeight Γ κ (infraredScale D.shell k) q ≤ point)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (pins : Finset (Fin (r + 1))) (root : Fin (r + 1)) (hroot : root ∈ pins)
    (α : Fin (q + q + n) → JetLeg) (y : Fin (q + q + n) → ℤ × ℤ)
    (m : Fin (r + 1) → ℕ) (src : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (hpos : ∀ i ∈ pins, 0 < m i) (hzero : ∀ i ∉ pins, m i = 0)
    (hsrc : ∀ v ∈ pins, ∀ (j : Fin (m v)) (l : Fin (m root)),
      ‖rgIntegerDisplacement (src v j - src root l)‖ ≤ b * N / (2 * Real.sqrt 2))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ l, ‖B l‖ ≤ 1)
    (hGram : ∀ l v, finiteVolumeJetBBFUnitPairing Γ τ g (infraredScale D.shell k)
      (cGram * infraredScale D.shell k) l v = ⟪A l, B v⟫_ℂ)
    (U S : (i : Fin (r + 1)) → (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (hU : ∀ i x t, U i (fun j => x j + t) = U i x)
    (coeff : ℂ) (ordinary : ℝ) (hordinary : 0 ≤ ordinary)
    (profile : pins → (ℤ × ℤ) → ℝ) (hprofile₀ : ∀ v x, 0 ≤ profile v x)
    (hprofile : ∀ v, Summable (profile v)) :
    let s := infraredScale D.shell k
    let X := Fin (r + 1) → ℤ × ℤ
    let Pinned := HmsosSampledShellPinnedAnchors Γ pins
    let base (p : Pinned) (i : Fin (r + 1)) :=
      if hi : i ∈ pins then p.1 ⟨i, hi⟩ else infraredTorusImageEquiv Γ (p.2.val i, 0)
    let lifted (x : X) (j : Fin (q + q + n)) := y j + x (a.owner j)
    let child (x : X) (i : Fin (r + 1)) :=
      Fin.append (src i) (fun j => lifted x ((a.words i).get j))
    let endpoint (x : Fin (q + q + n) → ℤ × ℤ) := coeff * ∏ i,
      (if i ∈ pins then S i else U i) (fun j => x ((a.words i).get j))
    (∀ p : Pinned, ‖endpoint (lifted (base p))‖ *
      (∏ i, jetPositionWeight (κ + c) s (child (base p) i)) ≤
        ordinary * ∏ v : pins, profile v (p.1 v)) →
    let G := fun l m : JetLeg × (ℤ × ℤ) =>
      τ (infraredLabelFlavor l.1.1) (l.2 - m.2) *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l m
    let tree (z : Fin (q + q + n) → ℤ × ℤ) := contractionCovarianceProduct
      (jetKernelOneStepCovariance G (fun i => (α (Fin.castAdd n i), z (Fin.castAdd n i)))) h.2.val
    let J (x : Fin (r + 1) → Q[Γ]) := jetKernelOneStepCovariance
      (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)) (fun i =>
        let j := Fin.castAdd n i
        (α j, (y j : Q[Γ]) + x (a.owner j)))
    let residual (x : Fin (r + 1) → Q[Γ]) := ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex (J x) t h.2.val).det
    let weight (z : Fin (q + q + n) → Q[Γ]) :=
      finiteVolumeJetBBFPositionWeight Γ κ s (fun i : Fin n => z (Fin.natAdd (q + q) i))
    let Image := {δ : Fin (r + 1) → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}
    let row (p : X × Image) := if ∃ i ∈ pins, p.2.val i ≠ 0 then
      endpoint (fun j => lifted p.1 j - (p.2.val (a.owner j)).val) *
        tree (lifted p.1) * residual (fun i => (p.1 i : Q[Γ])) else 0
    let mass (p : X × Image) := weight (fun j => (lifted p.1 j : Q[Γ])) * ‖row p‖
    Summable mass ∧
      (s ^ 2) ^ r * (∑' p, mass p) ≤
        Real.exp (-c * Real.sqrt (s * (b * N / (2 * Real.sqrt 2)))) *
          ordinary * (∏ v, ∑' x, profile v x) * ((point ^ (pins.card - 1) * (c₁ / cGram) ^ (r - (pins.card - 1))) *
          (s ^ 2) ^ (pins.card - 1)) := by
  classical
  intro s X Pinned base lifted child endpoint hprof G tree J residual weight Image row mass
  let output (p : Pinned) (i : Fin n) := (lifted (base p) (Fin.natAdd (q + q) i) : Q[Γ])
  have hout (p : Pinned) (i : Fin n) : ∃ j v, output p i = (child (base p) j v : Q[Γ]) := by
    let u : Fin (q + q + n) := Fin.natAdd (q + q) i
    let j := a.owner u
    refine ⟨j, Fin.natAdd (m j) (a.wordSlot u), ?_⟩
    dsimp only [output, child, u, j]
    rw [Fin.append_right, a.get_wordSlot]
  have hBound := hmsosSampledShell_sourceImageRows_le_of_separateLineBudgets Γ P hb hN hκ hc hshape
    D k c₁ cΓ cGram point hcGram hPoint τ hτ g hg hwide hpoint a h pins root hroot α y m src hpos
    hzero hsrc A B hA hB hGram ordinary hordinary profile hprofile₀ hprofile output hout
    (fun p => endpoint (lifted (base p))) hprof
  have hReindex := (hmsosSampledShell_sourceImage_readout Γ pins root hroot a y U S hU coeff
    tree residual weight).2
  let I := {η : Fin (r + 1) → Γ // η root = 0}
  let pinnedRow (p : Pinned × I) := if ∃ i ∈ pins, p.2.val i ≠ 0 then
    endpoint (lifted (base p.1)) *
      tree (fun j => lifted (base p.1) j + (p.2.val (a.owner j)).val) * residual p.1.2.val
    else 0
  let pinnedMass (p : Pinned × I) := weight (fun j => (lifted (base p.1) j : Q[Γ])) * ‖pinnedRow p‖
  have hRead (p : Pinned) :
      (fun i : Fin (q + q) =>
        let j := Fin.castAdd n i
        (α j, (lifted (base p) j : Q[Γ]))) =
      (fun i =>
        let j := Fin.castAdd n i
        (α j, (y j : Q[Γ]) + p.2.val (a.owner j))) := by
    funext i
    dsimp only
    refine congrArg (Prod.mk (α (Fin.castAdd n i))) ?_
    rw [show lifted (base p) (Fin.castAdd n i) = y (Fin.castAdd n i) + base p (a.owner (Fin.castAdd n i)) from rfl,
      QuotientAddGroup.mk_add]
    congr 1
    by_cases hp : a.owner (Fin.castAdd n i) ∈ pins
    · simpa only [base, dite_eq_left hp] using (p.2.property ⟨_, hp⟩).symm
    · simp only [base, dite_eq_right hp, infraredTorusImageEquiv_quotient]
  dsimp only at hBound
  have hReindex' :
      (Summable pinnedMass ↔ Summable mass) ∧ (∑' p, pinnedMass p) = ∑' p, mass p := by
    simpa only [pinnedMass, pinnedRow, mass, row, endpoint, lifted, base, mul_assoc] using hReindex
  let preResidual (p : Pinned) :=
    ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex
        (jetKernelOneStepCovariance (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s))
          (fun i => (α (Fin.castAdd n i), (lifted (base p) (Fin.castAdd n i) : Q[Γ]))))
        t h.2.val).det
  have hEq (p : Pinned) : preResidual p = residual p.2.val := by
    dsimp only [preResidual]
    rw [hRead]
  let rawMass (p : Pinned × I) := weight (fun j => (lifted (base p.1) j : Q[Γ])) *
    ‖if ∃ i ∈ pins, p.2.val i ≠ 0 then
      endpoint (lifted (base p.1)) *
        (tree (fun j => lifted (base p.1) j + (p.2.val (a.owner j)).val) * preResidual p.1)
      else 0‖
  have hMass : Summable rawMass ∧ (s ^ 2) ^ r * (∑' p, rawMass p) ≤
      Real.exp (-c * Real.sqrt (s * (b * N / (2 * Real.sqrt 2)))) *
        ordinary * (∏ v, ∑' x, profile v x) * ((point ^ (pins.card - 1) * (c₁ / cGram) ^ (r - (pins.card - 1))) *
          (s ^ 2) ^ (pins.card - 1)) := hBound
  have hEqual : rawMass = pinnedMass := by
    funext p
    simp only [rawMass, pinnedMass, pinnedRow, hEq, mul_assoc]
  rw [hEqual] at hMass
  exact ⟨hReindex'.1.mp hMass.1, hReindex'.2 ▸ hMass.2⟩

end TiltedIsing.Impl.Transfer

end
