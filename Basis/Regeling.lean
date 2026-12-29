/-!
# Basis: regelingsgegevens

Elke regeling heeft een eigen map onder `Wetgeving/<laag>/` met een `Regeling.lean`: de gegevens
van de regeling en de imports van al haar modules. Een bron die geen regelgeving is, staat onder
`Bronnen/` en heeft een `Bron.lean`. Een uitspraak staat onder `Rechtspraak/` en heeft een
`Uitspraak.lean`. Een besluit uit het Staatsblad of de Staatscourant dat geen regels stelt, staat onder `Bekendmakingen/` en heeft een
`Bekendmaking.lean`. De mapnaam is de sleutel van de regeling, bijvoorbeeld in
`vereist Alcoholwet art "3" …` (zie `Basis.Verwijzing`).
-/

namespace Wetgeving

/-- Het soort regeling. -/
inductive Soort where
  | grondwet | wet | amvb | ministerieleRegeling
  | euVerordening | euRichtlijn | verdrag
  /-- Verordening van provincie, waterschap of gemeente, ook een omgevingsplan. -/
  | verordening
  /-- Aanwijzingsbesluit, nadere regels of ander besluit van een bestuursorgaan. -/
  | besluit
  | beleidsregel
  /-- Rechterlijke uitspraak; geen regelgeving, hoort onder `Rechtspraak/`. -/
  | uitspraak
  /-- Geen regelgeving; hoort onder `Bronnen/`. -/
  | overig
  deriving DecidableEq, Repr, Inhabited

structure Regelingsgegevens where
  /-- Officiële of gangbare naam. -/
  naam : String
  soort : Soort
  /-- Identificatie in het officiële register: BWBR…, BWBV…, CVDR…, ECLI:…, CELEX:…, stcrt-… of gmb-…. -/
  id : Option String := none
  /-- Verdere identificaties, als één map meer documenten beslaat (de boeken van het BW). -/
  overigeIds : List String := []
  /-- Eerste dag van de gebruikte toestand in het Basiswettenbestand. Beslaat de map meer documenten, dan
  een dag waarop van elk de gebruikte versie gold. -/
  toestand : Option String := none
  /-- Eerste dag waarop de regeling niet meer gold. `tools/actualiteit.py` vult dit in. -/
  vervallen : Option String := none
  /-- Brondocument in de gebruikte versie. -/
  bron : Option String := none
  deriving Repr, Inhabited

end Wetgeving
