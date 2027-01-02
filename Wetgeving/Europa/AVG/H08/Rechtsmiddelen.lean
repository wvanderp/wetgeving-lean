import Basis.Verwijzing

/-!
# Algemene verordening gegevensbescherming, art. 80 en 82: belangenorganisaties en schadevergoeding

Bron: Verordening (EU) 2016/679, Nederlandse tekst (CELEX 32016R0679), opgehaald bij het
Publicatiebureau van de EU. Latere rectificaties zijn niet verwerkt.
<https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:32016R0679>
-/

namespace Wetgeving.AVG

/-- Een organisatie die voor betrokkenen opkomt (art. 80 lid 1). -/
@[artikel "80" 1]
structure Belangenorganisatie where
  zonderWinstoogmerk : Bool := true
  geldigOpgericht : Bool := true
  statutenOpenbaarBelang : Bool := true
  /-- "actief is op het gebied van de bescherming van de rechten en vrijheden van de betrokkene" -/
  actiefOpDitGebied : Bool := true
  deriving DecidableEq, Repr

/-- Wat de organisatie vraagt (art. 80). -/
@[artikel "80" 1, artikel "80" 2]
inductive Organisatieactie where
  /-- De rechten van art. 77, 78 en 79: klagen, of een verbod of gebod vragen. -/
  | klachtOfVordering
  /-- Het recht van art. 82. -/
  | schadevergoeding
  deriving DecidableEq, Repr

/-- Art. 80: mag de organisatie dit? Met een opdracht van de betrokkene wel, voor schadevergoeding alleen als het nationale recht dat toelaat (lid 1).
Zonder opdracht alleen als het nationale recht dat bepaalt (lid 2), en dat kan volgens lid 2 alleen voor een klacht of vordering. Of lid 1 zelf schadevergoeding
zonder opdracht uitsluit, is aan het Hof van Justitie gevraagd (C-723/26). `nationaalRecht`: het nationale recht voorziet erin. -/
@[artikel "80" 1, artikel "80" 2]
def Belangenorganisatie.mag (o : Belangenorganisatie) (a : Organisatieactie) (opdracht nationaalRecht : Bool) : Bool :=
  o.zonderWinstoogmerk && o.geldigOpgericht && o.statutenOpenbaarBelang && o.actiefOpDitGebied &&
    (match a with
      | .klachtOfVordering => opdracht || nationaalRecht
      | .schadevergoeding => opdracht && nationaalRecht)

/-- **Een verbod kan een organisatie ook zonder opdracht vragen, als het nationale recht dat regelt; geld niet.** -/
theorem art80_zonderOpdracht (o : Belangenorganisatie) (n : Bool) : o.mag .schadevergoeding false n = false ∧
    ({} : Belangenorganisatie).mag .klachtOfVordering false n = n := by
  cases n <;> simp [Belangenorganisatie.mag]

/-- Art. 82 lid 1 tot en met 3: recht op vergoeding van materiële of immateriële schade door een inbreuk, tenzij de verwerkingsverantwoordelijke
bewijst dat hij "op geen enkele wijze verantwoordelijk is". -/
@[artikel "82" 1, artikel "82" 2, artikel "82" 3]
def art82_schadevergoeding (inbreuk schadeDaardoor bewijstNietVerantwoordelijk : Bool) : Bool :=
  inbreuk && schadeDaardoor && !bewijstNietVerantwoordelijk

/-- **Een inbreuk alleen levert nog geen geld op**: er moet ook schade zijn. Is die er, dan betaalt de verwerkingsverantwoordelijke, tenzij hij bewijst dat hem niets te verwijten valt. -/
theorem art82_schadeNodig (i b : Bool) : art82_schadevergoeding i false b = false ∧ art82_schadevergoeding true true b = !b := by
  cases i <;> cases b <;> decide

end Wetgeving.AVG
