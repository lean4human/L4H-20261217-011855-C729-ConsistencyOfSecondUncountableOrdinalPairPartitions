import Mathlib

private def e1170MembershipLanguage : FirstOrder.Language.{0, 0} where
  Functions := fun _ => Empty
  Relations := fun arity => PLift (arity = 2)

private def e1170MembershipStructure {V : Type} (mem : V → V → Prop) :
    e1170MembershipLanguage.Structure V where
  funMap := fun {n} (symbol : Empty) _ => Empty.elim symbol
  RelMap := fun {n} (symbol : PLift (n = 2)) args =>
    mem (args (Fin.cast symbol.down.symm (0 : Fin 2)))
      (args (Fin.cast symbol.down.symm (1 : Fin 2)))

private def e1170Empty {V : Type} (mem : V → V → Prop) (a : V) : Prop :=
  ∀ x, ¬ mem x a

private def e1170Subset {V : Type} (mem : V → V → Prop) (a b : V) : Prop :=
  ∀ x, mem x a → mem x b

private def e1170Pair {V : Type} (mem : V → V → Prop) (p a b : V) : Prop :=
  ∀ x, mem x p ↔ x = a ∨ x = b

private def e1170OrderedPair {V : Type} (mem : V → V → Prop) (p a b : V) : Prop :=
  ∃ singleton doubleton, e1170Pair mem singleton a a ∧ e1170Pair mem doubleton a b ∧
    e1170Pair mem p singleton doubleton

private def e1170GraphRel {V : Type} (mem : V → V → Prop) (g x y : V) : Prop :=
  ∃ p, mem p g ∧ e1170OrderedPair mem p x y

private def e1170Function {V : Type} (mem : V → V → Prop) (g a b : V) : Prop :=
  (∀ p, mem p g → ∃ x y, mem x a ∧ mem y b ∧ e1170OrderedPair mem p x y) ∧
  ∀ x, mem x a → ∃! y, mem y b ∧ e1170GraphRel mem g x y

private def e1170Bijection {V : Type} (mem : V → V → Prop) (g a b : V) : Prop :=
  e1170Function mem g a b ∧
  ∀ y, mem y b → ∃! x, mem x a ∧ e1170GraphRel mem g x y

private def e1170Successor {V : Type} (mem : V → V → Prop) (a b : V) : Prop :=
  ∀ x, mem x b ↔ mem x a ∨ x = a

private def e1170ZFC {V : Type} (mem : V → V → Prop) : Prop :=
  letI : e1170MembershipLanguage.Structure V := e1170MembershipStructure mem
  -- Separation and Replacement range over actual first-order formulas with parameters.
  (∀ a b, (∀ x, mem x a ↔ mem x b) → a = b) ∧
  (∃ a, e1170Empty mem a) ∧
  (∀ a b, ∃ p, e1170Pair mem p a b) ∧
  (∀ a, ∃ u, ∀ x, mem x u ↔ ∃ b, mem b a ∧ mem x b) ∧
  (∀ a, ∃ p, ∀ x, mem x p ↔ e1170Subset mem x a) ∧
  (∃ a, (∃ e, mem e a ∧ e1170Empty mem e) ∧
    ∀ x, mem x a → ∃ s, mem s a ∧ e1170Successor mem x s) ∧
  (∀ a, (∃ x, mem x a) → ∃ x, mem x a ∧ ∀ y, mem y x → ¬ mem y a) ∧
  (∀ (n : ℕ) (φ : e1170MembershipLanguage.Formula (Fin (n + 1)))
      (params : Fin n → V) (a : V),
    ∃ b, ∀ x, mem x b ↔ mem x a ∧ φ.Realize (Fin.cases x params)) ∧
  (∀ (n : ℕ) (φ : e1170MembershipLanguage.Formula (Fin (n + 2)))
      (params : Fin n → V) (a : V),
    (∀ x, mem x a → ∃! y, φ.Realize (Fin.cases x (Fin.cases y params))) →
    ∃ b, ∀ y, mem y b ↔ ∃ x, mem x a ∧ φ.Realize (Fin.cases x (Fin.cases y params))) ∧
  (∀ a, (∀ x, mem x a → ∃ y, mem y x) →
    ∃ u g, (∀ y, mem y u ↔ ∃ x, mem x a ∧ mem y x) ∧
      e1170Function mem g a u ∧
      ∀ x y, mem x a → e1170GraphRel mem g x y → mem y x)

private def e1170Ordinal {V : Type} (mem : V → V → Prop) (a : V) : Prop :=
  (∀ x, mem x a → e1170Subset mem x a) ∧
  ∀ x y, mem x a → mem y x → e1170Subset mem y x

private def e1170Cardinal {V : Type} (mem : V → V → Prop) (a : V) : Prop :=
  e1170Ordinal mem a ∧ ∀ b, mem b a → ¬ ∃ g, e1170Bijection mem g a b

private def e1170NonzeroLimit {V : Type} (mem : V → V → Prop) (a : V) : Prop :=
  e1170Ordinal mem a ∧ (∃ x, mem x a) ∧
  ∀ x, mem x a → ∃ y, mem y a ∧ e1170Successor mem x y

private def e1170Omega {V : Type} (mem : V → V → Prop) (a : V) : Prop :=
  e1170NonzeroLimit mem a ∧ ∀ b, mem b a → ¬ e1170NonzeroLimit mem b

private def e1170NextCardinal {V : Type} (mem : V → V → Prop) (a b : V) : Prop :=
  e1170Cardinal mem b ∧ mem a b ∧
  ∀ c, mem c b → mem a c → ¬ e1170Cardinal mem c

private def e1170Pairs {V : Type} (mem : V → V → Prop) (k pairs : V) : Prop :=
  ∀ p, mem p pairs ↔ ∃ x y, mem x k ∧ mem y k ∧ mem x y ∧ e1170OrderedPair mem p x y

private def e1170OrderIso {V : Type} (mem : V → V → Prop) (g a h : V) : Prop :=
  e1170Bijection mem g a h ∧
  ∀ i j x y, mem i a → mem j a → mem x h → mem y h →
    e1170GraphRel mem g i x → e1170GraphRel mem g j y → (mem i j ↔ mem x y)

private def e1170PartitionProperty {V : Type} (mem : V → V → Prop) (k : V) : Prop :=
  ∃ zero one two pairs, e1170Empty mem zero ∧
    e1170Successor mem zero one ∧ e1170Successor mem one two ∧
    e1170Pairs mem k pairs ∧
    ∀ alpha, mem alpha k → ∀ coloring, e1170Function mem coloring pairs two →
      ∃ h iso color, e1170Subset mem h k ∧ e1170OrderIso mem iso alpha h ∧ mem color two ∧
        ∀ x y, mem x h → mem y h → mem x y →
          ∃ p, e1170OrderedPair mem p x y ∧ e1170GraphRel mem coloring p color

/-- Semantic consistency of ZFC with the single ordinal partition sentence in item 7.86. -/
def wishpool_target_prop : Prop :=
  ∃ (V : Type) (mem : V → V → Prop), e1170ZFC mem ∧
    ∃ omega omegaOne omegaTwo, e1170Omega mem omega ∧
      e1170NextCardinal mem omega omegaOne ∧ e1170NextCardinal mem omegaOne omegaTwo ∧
      e1170PartitionProperty mem omegaTwo
