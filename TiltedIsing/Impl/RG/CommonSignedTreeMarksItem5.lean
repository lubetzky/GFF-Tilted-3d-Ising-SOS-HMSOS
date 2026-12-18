-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelMarks
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelReferencePrefix
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSinePrefixReserve

/-! # Two-path comparison of ordered source expansions -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators ENNReal

/-- The ordinary endpoint and prescribed prefix, together with the positive
source endpoint and the normalized local source schedule. The reference
readout is common to both expansions in a comparison. -/
structure Item5Expansion (D : KernelChart) where
  ordinary : JetKernel D.p
  history : ℕ → JetFlowLocalVector × ℂ
  initial : PosWord → Raw
  source : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ

namespace Item5Expansion

variable {D : KernelChart}

/-- Use the production ordinary prefix in the sourced step. -/
noncomputable def state (X : Item5Expansion D) (j : ℕ) : KernelState D j :=
  (fun i => X.history i.val, D.prescribed X.ordinary X.history j)

/-- The empty word is handled by the ordinary state. -/
def positiveWords (U : PosWord → Raw) : SourceWord → Raw
  | [] => fun _ _ _ => 0
  | e :: es => U (e, es)

/-- The one-source remainder is the chart's fixed sampled trim. At higher orders
the entire field-bearing coefficient is propagated. -/
noncomputable def remainder (X : Item5Expansion D) (j : ℕ) : SourceWord → Raw :=
  positiveWords (D.sourcePrefix X.state X.initial X.source (j + 1))

/-- Connected scalar from this shell alone. -/
noncomputable def scalar (X : Item5Expansion D) (j : ℕ) : SourceWord → Raw :=
  let u := X.state j
  let U := D.sourceInput u (D.sourcePrefix X.state X.initial X.source j) (X.source j)
  fun e => sourceRGRawSector (n := 0) (fun _ _ => connectedScalar (D.pair u.1) U e)

/-- The outgoing divisor evaluated on the very prefix used in the step. -/
noncomputable def outgoingRatio (X : Item5Expansion D) (ref : ReferenceScalar) (j : ℕ) : ℂ :=
  ref j (quarticPrefix (X.state j).1) (ratioPrefix (X.state j).1)

/-- The quartic beta observation units. For a positive source order,
this is the zero-momentum quartic coefficient with the first source kept
fixed. The incoming quartic subtraction is in the empty word. The
positive-order quartic readout is an observation of the sourced kernel. -/
noncomputable def beta (X : Item5Expansion D) (ref : ReferenceScalar) (j : ℕ) :
    SourceWord → Raw
  | [] => sourceRGRawSector (fun a x =>
      if a = jetQuarticWord ∧ x = 0 then
        D.betaAtReferenceRatio (X.state j).1 (D.step (X.state j).1 (X.state j).2)
          (X.outgoingRatio ref j) else 0)
  | e :: es => sourceRGRawSector (fun a x =>
      if a = jetQuarticWord ∧ x = (fun _ => anchor e) then
        (∑' y : Fin 4 → Pt, X.remainder j (e :: es) 4 jetQuarticWord y) /
          (1 + X.outgoingRatio ref j) ^ 2 else 0)

/-- The readout of a single unit local source insertion. The shell-zero
insertion belongs to the endpoint. The positive-shell insertion is in
normalized fields. Subtract the direct local carry at its birth shell. -/
noncomputable def oneSourceRecursion (X : Item5Expansion D) (ref : ReferenceScalar)
    (j k : ℕ) (e : CoefficientRgEdge) (v w v' w' : Fin 2) : ℂ :=
  let unit : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ :=
    fun f a b => if f = e ∧ a = v ∧ b = w then 1 else 0
  let R : PosWord → Raw := fun f =>
    if k = 0 ∧ f.2 = [] then sourceLocal f.1 (unit f.1) else fun _ _ _ => 0
  let l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ :=
    fun i f => if i = k then unit f else fun _ _ => 0
  let U := D.sourceInput (X.state j) (D.sourcePrefix X.state R l j) (l j)
  (D.sourceRead (X.state j).1 U e ![jetBlackLabel v', jetWhiteLabel w'] -
    (if j = k then unit e v' w' else 0)) / (1 + X.outgoingRatio ref j)

end Item5Expansion

/-- The wide endpoint budget in ordered Taylor coefficients. A degree and
spatial reserve is taken before extracting a fixed positive order. -/
noncomputable def item5EndpointMass (U : SourceWord → Raw) (κ b s ρ : ℝ) : ENNReal :=
  ∑' m : ℕ, ENNReal.ofReal (ρ ^ (m + 1)) * ∑' n : ℕ, jointSectorMass U κ b s n m

/-- Subtraction of two ordered coefficients in the same output sector. -/
def item5Difference (U V : SourceWord → Raw) : SourceWord → Raw :=
  fun e n a x => U e n a x - V e n a x

/-- Primitive line and Gram control in the units used for the signed
telescope. The sine displacement estimate is used at positive shells. -/
def KernelChart.item5ShellControl (D : KernelChart) (j : ℕ)
    (g : JetKernelOneStepPairingData D.p) (κ c₁ cΓ M : ℝ) : Prop :=
  let s := infraredScale D.shell j
  match D.loc, j with
  | .sine, _ + 1 => Nonempty (SineBranchShellControl g κ s c₁ cΓ M)
  | _, _ => Nonempty (JetKernelTreeShellControl g κ s c₁ cΓ)

/-- Primitive admissibility at the stronger input weights. The source
endpoint includes its free component, so its budget need not be small
with the ordinary running coefficients. -/
def Item5Expansion.Admissible {D : KernelChart} (X : Item5Expansion D)
    (ref : ReferenceScalar) (κ b ρ Cend Cz Cs c₁ cΓ M δ η : ℝ) (J : ℕ) : Prop :=
  (X.history 0).2 = 0 ∧
  X.ordinary.normAt κ b (infraredScale D.shell 0) ≤ ENNReal.ofReal δ ∧
  SourceLaw X.initial ∧ KernelChart.sourceSymmetry X.initial ∧ SourceTranslation D.p X.initial ∧
  item5EndpointMass (Item5Expansion.positiveWords X.initial) κ b
    (infraredScale D.shell 0) ρ ≤ ENNReal.ofReal Cend ∧
  (∀ j ≤ J, ‖(X.history j).1‖ ≤ δ ∧
    ‖(X.history j).2‖ ≤ Cz * δ ^ 2 ∧ ‖X.outgoingRatio ref j‖ ≤ Cz * δ ^ 2 ∧
    (∀ e v w, ‖X.source j e v w‖ ≤ Cs * (2 : ℝ) ^ (η * (j : ℝ))) ∧
    D.item5ShellControl j (D.oldUnitPair (X.state j).1) κ c₁ cΓ M)

/-- Dimensionless sizes of the primitive changes. A zero covariance mark
is allowed through literal equality, since shell control uses positive
line and squared Gram constants. -/
def Item5Expansion.DifferenceBudget {D : KernelChart} (X Y : Item5Expansion D)
    (ref : ReferenceScalar) (κ b ρ c₁ cΓ M η aIn : ℝ) (a : ℕ → ℝ) (J : ℕ) : Prop :=
  0 ≤ aIn ∧
  (X.ordinary.add (Y.ordinary.smul (-1))).normAt κ b (infraredScale D.shell 0) ≤
    ENNReal.ofReal aIn ∧
  item5EndpointMass
    (item5Difference (Item5Expansion.positiveWords X.initial)
      (Item5Expansion.positiveWords Y.initial)) κ b (infraredScale D.shell 0) ρ ≤
    ENNReal.ofReal aIn ∧
  ∀ t ≤ J, 0 ≤ a t ∧
    ‖(X.history t).1 - (Y.history t).1‖ + ‖(X.history t).2 - (Y.history t).2‖ +
      ‖X.outgoingRatio ref t - Y.outgoingRatio ref t‖ ≤ a t ∧
    (∀ e v w, ‖X.source t e v w - Y.source t e v w‖ ≤
      a t * (2 : ℝ) ^ (η * (t : ℝ))) ∧
    let g := D.oldUnitPair (X.state t).1
    let g' := D.oldUnitPair (Y.state t).1
    (g = g' ∨ ∃ dg : JetKernelOneStepPairingData D.p,
      g.perturb dg 1 = g' ∧ D.item5ShellControl t dg κ (a t * c₁) (a t * cΓ) M)

/-- Regression statement for the original two-path estimate on the
production ordered source prefix, with a shared valid sampler.
See Lemma 5.32 [`lem:marked-source-comparison`]. The source-order index in the norm is one less than the
order because its first source is pinned. The degree sum is part of the
remainder bound. The separate unit-insertion estimate has no source
growth factor. -/
def KernelChart.Item5Draft (D : KernelChart)
    (ref : ReferenceScalar) (c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs : ℝ) : Prop :=
  (∀ j, D.sampler.Valid D.shell (j + 1)) →
  0 < c₁ → 0 < cΓ → 1 ≤ M → 0 < κ₀ → 0 < ℓ → ℓ ≤ 1 / 192 →
  0 < ρ → 0 < Cend → 0 ≤ Cz → 0 < Cs →
  ∃ κ κWide b bWide δ₀ η₀ : ℝ,
    0 < κ ∧ Real.sqrt 2 * κ ≤ κWide ∧ κWide ≤ κ₀ ∧
    1 ≤ b ∧ 2 * b ≤ bWide ∧
    0 < δ₀ ∧ max δ₀ (Cz * δ₀ ^ 2) ≤ min (1 / 96) (1 - (2 : ℝ) ^ (-(2 * ℓ))) ∧
    0 < η₀ ∧
    ∀ m : ℕ, 0 < m → ∃ Cₘ : ℝ, 0 < Cₘ ∧
      ∀ (X Y : Item5Expansion D) (δ η : ℝ) (j : ℕ) (aIn : ℝ) (a : ℕ → ℝ),
        0 ≤ δ → δ ≤ δ₀ → 0 ≤ η → η ≤ η₀ →
        X.Admissible ref κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η j →
        Y.Admissible ref κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η j →
        X.DifferenceBudget Y ref κWide bWide ρ c₁ cΓ M η aIn a j →
        let s := infraredScale D.shell (j + 1)
        let E := ENNReal.ofReal (Cₘ * (2 : ℝ) ^ ((m : ℝ) * η * (j : ℝ)) *
          activities j (1 / 4) aIn a)
        jointSectorMass (item5Difference (Y.scalar j) (X.scalar j)) κ b s 0 (m - 1) ≤ E ∧
        (∑' n, jointSectorMass (item5Difference (Y.remainder j) (X.remainder j))
          κ b s n (m - 1)) ≤ E ∧
        jointSectorMass (item5Difference (Y.beta ref j) (X.beta ref j)) κ b s 4 (m - 1) ≤ E ∧
        (m = 1 → ∀ k ≤ j, ∀ e v w v' w',
          ‖Y.oneSourceRecursion ref j k e v w v' w' -
            X.oneSourceRecursion ref j k e v w v' w'‖ ≤
            Cₘ * memory (1 / 4) j k * activities j (1 / 4) aIn a)

end TiltedIsing.Impl.RG.Packet3
