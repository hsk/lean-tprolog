// 命題 = 型。証明 = その型の値。
type Eq<A, B> = (<T>() => T extends A ? 1 : 2) extends (<T>() => T extends B ? 1 : 2) ? true : false;
type Assert<T extends true> = T;

// 自然数をタプルの長さで表す
type Nat = unknown[];
type Z = [];
type S<N extends Nat> = [unknown, ...N];
type Add<A extends Nat, B extends Nat> = A extends [unknown, ...infer R extends Nat] ? S<Add<R, B>> : B;

type Two = S<S<Z>>;
type Four = S<S<S<S<Z>>>>;
// 具体的な式: 2 + 2 = 4 は型検査で証明される
type P1 = Assert<Eq<Add<Two, Two>, Four>>;

// union = または、交差 = かつ、部分型 = 含意（値のレベル）
type And<A, B> = A & B;
type Or<A, B> = A | B;
declare const a: { tag: "A" };
declare const b: { tag: "B" };
// A ⊢ A ∨ B（または の導入）
const orIntro: Or<{ tag: "A" }, { tag: "B" }> = a;
// A ∧ B ⊢ A（かつ の除去）
declare const ab: And<{ tag: "A" }, { x: 1 }>;
const andElim: { tag: "A" } = ab;
// 場合分け（または の除去）
function orElim(v: Or<{ tag: "A" }, { tag: "B" }>): string {
  switch (v.tag) { case "A": return "a"; case "B": return "b"; }
}

// 偽の主張は検査で落ちる: 2 + 2 = 5
// @ts-expect-error
type Bad = Assert<Eq<Add<Two, Two>, S<Four>>>;

// 全称（∀n. n + 0 = n）: 型変数に対しては、条件型が畳めず証明できない
// @ts-expect-error
type Forall<N extends Nat> = Assert<Eq<Add<N, Z>, N>>;
