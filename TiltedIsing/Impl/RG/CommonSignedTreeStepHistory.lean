-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeStepObserved

/-! # Sequential observed steps with prescribed locals -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The slow-momentum symbols at every field degree. -/
abbrev SymbolFamily := (n : ℕ) → (Fin n → Fin 4) → (Fin n → ℝ × ℝ) → ℂ

/-- A spatial representative in the chart class with the given symbol on
the full slow-momentum domain. The anchored series must sum to the symbol. -/
@[expose] def Fits (C : Set SourceRGRawKernel)
    (Ω : (k : ℕ) → Set (Fin (k + 1) → ℝ × ℝ))
    (R : SymbolFamily) (K : SourceRGRawKernel) : Prop :=
  K ∈ C ∧ ∀ k (a : Fin (k + 1) → Fin 4) q, q ∈ Ω k →
    HasSum (fun x : RGAnchoredPositionTuple k =>
      ∑ m : Fin (k + 1) → JetMultiIndex,
        K (k + 1) (fun i => (a i, m i)) x.val *
          jetSymbolPhase a q x.val * jetWordMultiplier a m q) (R (k + 1) a q)

/-- Add the prescribed old-unit locals to the unique fitted remainder. -/
@[expose] noncomputable def nextFull {C Ω R} (L : SourceRGRawKernel)
    (cert : ∃! K, Fits C Ω R K) : SourceRGRawKernel :=
  sourceRGRawAdd L cert.exists.choose

/-- A certificate cannot change the successor when the chart, domain,
symbol and prescribed locals are fixed. -/
theorem nextFull_eq_of_fits {C Ω R} (L : SourceRGRawKernel)
    (cert : ∃! K, Fits C Ω R K) {K : SourceRGRawKernel} (hK : Fits C Ω R K) :
    nextFull L cert = sourceRGRawAdd L K := by
  unfold nextFull
  exact congrArg (sourceRGRawAdd L) (cert.unique cert.exists.choose_spec hK)

section Prefix

variable {E : Type} (D : Data E) (e : E) (locals : ℕ → JetFlowLocalVector)
  (kinetic endpoint : (j : ℕ) → ConditionalRenormalizedTreesHistoryCoordinates j →
    SourceRGRawKernel)
  (C : Set SourceRGRawKernel) (Ω : (k : ℕ) → Set (Fin (k + 1) → ℝ × ℝ))
  (L : (j : ℕ) → ConditionalRenormalizedTreesHistoryCoordinates (j + 1) → SourceRGRawKernel)
  (F : ℕ → LatticeWindow) (P : ℕ → (k : ℕ) → Finset (RGAnchoredPositionTuple k))
  (u : ℕ → ℂˣ)

/-- Reachability by certified observed steps. In a successor the
prescribed old-unit local kernel excludes the separately inserted endpoint. -/
inductive CertifiedPrefix :
    (j : ℕ) → (ConditionalRenormalizedTreesHistoryCoordinates j × SourceRGRawKernel) → Prop
  | initial : CertifiedPrefix 0 (fun _ => (locals 0, 0), D.initial e)
  | succ {j : ℕ} {h : ConditionalRenormalizedTreesHistoryCoordinates j}
      {full : SourceRGRawKernel} (prev : CertifiedPrefix j (h, full))
      (cert : ∃! K, Fits C Ω
        (observedStep D h full (kinetic j h) (endpoint j h) (F j) (P j) (u j)).2.1 K) :
      CertifiedPrefix (j + 1)
        (let out := observedStep D h full (kinetic j h) (endpoint j h) (F j) (P j) (u j)
         let h' := Fin.snoc h (locals (j + 1), out.2.2.2.1)
         (h', nextFull (L j h') cert))

/-- Supply fitting certificates on the reachable states below depth J.
The chart class and momentum domain are fixed for the entire prefix. -/
@[expose] def PrefixFits (J : ℕ) : Prop :=
  ∀ (j : ℕ), j < J → ∀ (h : ConditionalRenormalizedTreesHistoryCoordinates j)
    (full : SourceRGRawKernel), CertifiedPrefix D e locals kinetic endpoint C Ω L F P u j
      (h, full) →
    ∃! K, Fits C Ω
      (observedStep D h full (kinetic j h) (endpoint j h) (F j) (P j) (u j)).2.1 K

variable {J : ℕ}

/-- Generate the prefix while retaining its reachability proof for use
in the next certificate. -/
@[expose] noncomputable def certifiedObservedPrefix
    (certs : PrefixFits D e locals kinetic endpoint C Ω L F P u J) :
    (j : ℕ) → j ≤ J →
      { pre : ConditionalRenormalizedTreesHistoryCoordinates j × SourceRGRawKernel //
        CertifiedPrefix D e locals kinetic endpoint C Ω L F P u j pre }
  | 0, _ => ⟨(fun _ => (locals 0, 0), D.initial e), .initial⟩
  | j + 1, hj =>
    let pre := certifiedObservedPrefix certs j (Nat.le_of_succ_le hj)
    let h := pre.val.1
    let full := pre.val.2
    let out := observedStep D h full (kinetic j h) (endpoint j h) (F j) (P j) (u j)
    let h' := Fin.snoc h (locals (j + 1), out.2.2.2.1)
    let cert := certs j (Nat.lt_of_succ_le hj) h full pre.property
    ⟨(h', nextFull (L j h') cert), .succ pre.property cert⟩

/-- Generate the history and full interaction using the unique fitted
remainder at each successor. The measured slope dresses the next shell. -/
@[expose] noncomputable def observedPrefix
    (certs : PrefixFits D e locals kinetic endpoint C Ω L F P u J)
    (j : ℕ) (hj : j ≤ J) :
    ConditionalRenormalizedTreesHistoryCoordinates j × SourceRGRawKernel :=
  (certifiedObservedPrefix D e locals kinetic endpoint C Ω L F P u certs j hj).val

/-- Each generated state is reachable by certified observed steps. -/
theorem observedPrefix_certified
    (certs : PrefixFits D e locals kinetic endpoint C Ω L F P u J)
    (j : ℕ) (hj : j ≤ J) :
    CertifiedPrefix D e locals kinetic endpoint C Ω L F P u j
      (observedPrefix D e locals kinetic endpoint C Ω L F P u certs j hj) :=
  (certifiedObservedPrefix D e locals kinetic endpoint C Ω L F P u certs j hj).property

/-- The next multiplier and field-unit conversion receive the same new
increment extracted from the previous unprescribed output. -/
theorem observedPrefix_succ_last
    (certs : PrefixFits D e locals kinetic endpoint C Ω L F P u J) {j : ℕ}
    (hj : j + 1 ≤ J) :
    let pre := observedPrefix D e locals kinetic endpoint C Ω L F P u certs j
      (Nat.le_of_succ_le hj)
    let next := observedPrefix D e locals kinetic endpoint C Ω L F P u certs (j + 1) hj
    (next.1 (Fin.last (j + 1))).2 =
      (observedStep D pre.1 pre.2 (kinetic j pre.1) (endpoint j pre.1)
        (F j) (P j) (u j)).2.2.2.1 := by
  simp only [observedPrefix, certifiedObservedPrefix, Fin.snoc_last]

/-- The next full interaction is fixed by any member of the chart class
that has the computed symbol on the prescribed domain. -/
theorem observedPrefix_succ_full_of_fits
    (certs : PrefixFits D e locals kinetic endpoint C Ω L F P u J) {j : ℕ}
    (hj : j + 1 ≤ J) (K : SourceRGRawKernel) :
    let pre := observedPrefix D e locals kinetic endpoint C Ω L F P u certs j
      (Nat.le_of_succ_le hj)
    let out := observedStep D pre.1 pre.2 (kinetic j pre.1) (endpoint j pre.1)
      (F j) (P j) (u j)
    Fits C Ω out.2.1 K →
      (observedPrefix D e locals kinetic endpoint C Ω L F P u certs (j + 1) hj).2 =
        sourceRGRawAdd (L j (Fin.snoc pre.1 (locals (j + 1), out.2.2.2.1))) K := by
  simp only [observedPrefix, certifiedObservedPrefix]
  intro hK
  exact nextFull_eq_of_fits _ _ hK

end Prefix

end TiltedIsing.Impl.RG.Packet3

