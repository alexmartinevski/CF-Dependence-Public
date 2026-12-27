# Published catalogue and reproducibility contract

This repository is the **public scholarly presentation** of the CF Dependence project, not the operational research workspace.

## Source of truth

- `website/data/publications.json` is the sole manually curated publication source.
- Every entry must have **publicly confirmed Zenodo publication** (published Version DOI, matching Concept DOI, date, author, license and the exact files).
- `website/data/news.json` holds separately curated public publication/news events. Historical events may cite any confirmed published Version DOI; unpublished draft DOIs are prohibited.
- The generator `website/tools/materialize_publications.py` validates the canonical catalogue and derives temporary site views. Do not edit generated `papers.json` and `data/scholarly/part-*.json` by hand.

## Versions and published files

A paper retains its stable P-number as a catalogue key, but **titles and scientific citations use the published title and DOI**, not the internal key. One Zenodo Concept DOI corresponds to a lineage of Version DOIs. Each published release is immutable in the catalogue; earlier releases remain in `releases`.

The current publication schema retains `pdf` for the **primary** PDF. An optional `files` list records its complete published set, with one `main` PDF and any `supplement` PDF or `reproducibility` ZIP. Each has its published exact filename, MD5 and byte size; the primary file metadata must match the `pdf` entry. The public article page exposes additional files as links to the published Zenodo record. Historical releases and their files are preserved.

`published_on` is the bibliographic date stored by Zenodo. When independently checked, optional `record_created_on` records the date of the public record's `created` timestamp. These dates can differ; neither field proves the exact first moment of public availability. The site labels record creation separately and keeps the bibliographic dates in citations and version history. Missing creation dates are never inferred.

The public scholarly PDF mirror is **optional** and allowed only if the downloaded bytes agree with the published Version DOI's PDF name, length, MD5 and %PDF signature. If the mirror cannot be confirmed, use the original Zenodo download URL.

## Scientific scope and claims

The catalogue gives three sourced mathematical results per paper (English and Russian) and its full approved description. Conditional claims must remain conditional. The P04 three-party bound is computer-assisted and its exact constant is not claimed known. P52 does **not** establish RH. Neither numerical experimentation nor incomplete Lean drafts constitute verified proofs.

`science.abstract_source_record_id` may pin the published source of an abstract separately from `results_source_record_id`, which identifies the version checked for selected results. Both must belong to the paper's confirmed release history. For existing entries without the optional abstract field, the abstract source defaults to the latest release. Static article pages display both source DOIs, so updated publication metadata does not silently reattribute previously checked theorem labels to a new manuscript.

Optional paper-level `editorial_context` records a dated, bilingual update with named external HTTPS sources. It is displayed separately before the published abstract and never enters the abstract, selected results, scholarly description or release metadata. P52's context records the external formally verified RH proof while retaining the paper's open admissibility and exact-κ₃ questions. Updating this note is not a new version of the paper.

New scientific results, historical claims and public catalogue changes require research approval and record verification, not just an API response or editor draft.

## Publishing and CI

Scientific publication is a **manual author action in Zenodo**; GitHub Actions in this public repository only build/read/validate the site. Updates should arrive in a PR with data and tests, then pass the site workflow before deployment. The private source-of-truth research and Zenodo transport machinery are not replicated in the public repository.

The initial GitHub release notes and `SHA256SUMS` describe the 28 September 2026 snapshot. They must not be interpreted as a checksum manifest of current `main`; current Zenodo filenames and MD5 are pinned per published version in the canonical catalogue.

## GitHub reading catalogue and new releases

The [paper catalogue](../papers/README.md) and [Lean catalogue](../formal/README.md) give an English reading route within GitHub. Each subject entry uses the same English summary as the website. Longer introductions and related titles come from `website/data/reader_pages.json`. The two existing, hand-written release guides for P04 and P52 retain their original file descriptions.

For new releases, deposit the paper PDF and any scientific PDF supplements together in Zenodo. Link to the corresponding GitHub article directory in the record. Place the matching PDF, buildable TeX, bibliography and figures as needed, and reproducibility instructions under `papers/Pxx/`. Include computational materials where relevant. Put Lean sources, pinned dependencies, statement coverage and build instructions under `formal/Pxx/`. Record the reviewed release commit and tag. Earlier deposits retain their historical files and DOIs.

A new paper with local files supplies `papers/Pxx/materials.json` containing the verified `version_doi` and a list named `files`. Each item records a relative `path`, a short English link `label`, `bytes` and `sha256`. The primary PDF must match the published filename, byte count and MD5. Run the website metadata checks before rebuilding the GitHub pages. From the repository root, use a fresh directory outside the checkout.

```sh
out=$(mktemp -d)
python3 tools/build_catalogue.py --root . --output "$out"
python3 tools/test_catalogue.py --root .
# Review the Markdown in "$out" before copying the two indexes and paper guides.
cp -R "$out/papers" "$out/formal" .
python3 tools/build_catalogue.py --root . --output . --check
```

The root README is editorial. A hand-written guide marked `<!-- cf:custom-page -->` must include its current version DOI. Never copy a private preview into a public branch. Submit the reviewed public changes through a pull request.
