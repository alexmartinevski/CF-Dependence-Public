# Eight Lean lemmas on product moments and stability

[Source](CF/ProductMoments.lean) · [P01](#p01) · [P53](#p53) · [P13](#p13) · [Build / Сборка](#build)

These lemmas verify specific steps in three papers by [Alexandr Martinevski](https://orcid.org/0009-0000-4230-4414). The links in the first column open the Lean declarations in `CF.ProductMoments`. The paper links point to the exact editions. The scope is limited to the implications below.

Восемь лемм проверяют отдельные шаги доказательств в трёх статьях. В первом столбце каждой таблицы даны ссылки на код, над таблицей — на соответствующую редакцию статьи. Вероятностные и асимптотические аргументы остаются в тексте статей.

## P01

[v4 · DOI](https://doi.org/10.5281/zenodo.25673753) · [Article](../../papers/P01/) · [Earlier companion for v3](../P01/)

| Lean | English | Русский |
| --- | --- | --- |
| [P01_re](CF/ProductMoments.lean#L9) | In the [zero-mean case](../../papers/P01/P01v4.tex#L767-L790), a point on the unit circle at squared distance $1-c^2$ from a positive real centre $c$ has real part $c$. | В [случае нулевого среднего](../../papers/P01/P01v4.tex#L767-L790) при $c>0$ из двух условий на расстояния следует $\\operatorname{Re} W=c$. |
| [P01_modulus](CF/ProductMoments.lean#L19) | In the [finite-support example](../../papers/P01/P01v4.tex#L927-L937), after independence gives a common product, the complex difference acquires that product as a factor. Its modulus acquires the product of moduli. | В [примере с конечным носителем](../../papers/P01/P01v4.tex#L927-L937) после применения независимости у комплексной разности выделяется общий множитель, а у её модуля — произведение модулей. |

The conditions on the two distances and the factorization by independence are inputs. / Условия на расстояния и разложение по независимости используются как исходные данные.

## P53

[v1 · DOI](https://doi.org/10.5281/zenodo.25673778) · [Article](../../papers/P53/) · [§7, before Corollary 7.1](../../papers/P53/P53v1.tex#L1316-L1324)

| Lean | English | Русский |
| --- | --- | --- |
| [P53_invariants](CF/ProductMoments.lean#L26) | The disk formulas $R=xy$ and $L^2=(1-x^2)(1-y^2)$ give $x^2+y^2=1+R^2-L^2$ and $x^2y^2=R^2$. | Из формул для центра $R$ и радиуса $L$ получаются сумма и произведение квадратов двух модулей. |
| [P53_unique](CF/ProductMoments.lean#L33) | Two nonnegative pairs producing the same centre and radius agree up to permutation, including at the boundary. | Две неотрицательные пары с одинаковыми центром и радиусом совпадают с точностью до перестановки, в том числе на границе. |

The disk description is an input. Both lemmas concern two means. / Описание тела в виде круга берётся из статьи. Обе леммы относятся к двум средним.

## P13

[v2 · DOI](https://doi.org/10.5281/zenodo.25673762) · [Article](../../papers/P13/) · [Theorem 9.1](../../papers/P13/P13v2.tex#L1601-L1618) · [Proof of Theorem 11.1](../../papers/P13/P13v2.tex#L2378-L2405)

| Lean | English | Русский |
| --- | --- | --- |
| [P13_branches](CF/ProductMoments.lean#L49) | With $t=\\sqrt h$ and $u=\\pi/d$, the difference between the two continuations of the leading terms in Theorem 9.1 is $2(t-u)^2$. | Разность продолжений ведущих выражений из теоремы 9.1 равна $2(t-u)^2$. Это тождество не устанавливает точку смены оптимизатора при конечном $d$. |
| [P13_tail](CF/ProductMoments.lean#L53) | For $b=rt\\ge 0$, $Y>2b$ and $Y\\le D+e$, the pointwise bound is $Y^2\\le 8((D-b)^2+e^2)$. | Из условий на $Y$ следует поточечная оценка с коэффициентом 8. В статье $D=D_0$, а $e$ — расстояние между исходной и округлённой точками. |
| [P13_gap](CF/ProductMoments.lean#L60) | Subtracting $p(1-p)(x+y)^2$ from $px^2+(1-p)y^2$ leaves the square $(px-(1-p)y)^2$. | Разность двух квадратичных выражений в условной оценке есть полный квадрат, в том числе при $p=0$ и $p=1$. |
| [P13_balance](CF/ProductMoments.lean#L64) | If $0\\le p\\le 1$ and $0\\le 2u\\le x+y$, the weighted sum of squares is at least $4p(1-p)u^2$. | При $x=x_+$, $y=x_-$ и $u=A-rt$ из ограничения на сумму расстояний следует условная нижняя оценка. |

The last three lemmas concern the proof of Theorem 11.1. Integration, conditional independence and asymptotic estimates are outside their scope. / Последние три леммы относятся к доказательству теоремы 11.1. Переход к ожиданию, условная независимость и асимптотические оценки в них не формализованы.

## Build

Use Git and [elan](https://github.com/leanprover/elan). The [toolchain](lean-toolchain) selects Lean 4.35.0. The [Lake configuration](lakefile.lean) pins mathlib to `f0b4c8150aa0dbc758aff1291410c5ae335aff3a`. Keep the [manifest](lake-manifest.json) unchanged.

Выполните из корня репозитория. Первая сборка загружает зависимости. Последняя команда повторяет вывод списка аксиом для каждой леммы.

```sh
cd formal/ProductMoments
lake exe cache get
lake build CF.ProductMoments
lake env lean CF/ProductMoments.lean
```

The expected axiom set for each lemma is `propext`, `Classical.choice` and `Quot.sound`. / Для каждой леммы ожидаются только эти три стандартные аксиомы.

The Lean source is available under [Apache 2.0](LICENSE). The articles and their TeX sources are licensed separately under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
