import Basis.Verwijzing

/-!
# Algemene verordening gegevensbescherming, art. 13, 14 en 17: inlichten en wissen

Bron: Verordening (EU) 2016/679, Nederlandse tekst (CELEX 32016R0679), opgehaald bij het
Publicatiebureau van de EU. Latere rectificaties zijn niet verwerkt.
<https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:32016R0679>

Art. 13 geldt voor gegevens die bij de betrokkene zelf zijn verzameld, art. 14 voor de rest. Wie mensen filmt met een camera die hij draagt,
verzamelt bij de betrokkene zelf: zo legt het Hof van Justitie de artikelen uit voor bodycams in het openbaar vervoer (C-422/24).
-/

namespace Wetgeving.AVG

/-- Hoe iemand is ingelicht over de verwerking van zijn gegevens (art. 13 en 14). -/
@[artikel "13", artikel "14"]
structure Inlichting where
  /-- Art. 13: bij de betrokkene zelf verzameld. Anders geldt art. 14. -/
  bijBetrokkene : Bool := true
  /-- Lid 1 en 2: onder meer wie verwerkt, waarvoor, op welke grond, hoe lang, en welke rechten er zijn. -/
  volledig : Bool := false
  /-- Art. 13 lid 1: "bij de verkrijging". Art. 14 lid 3: binnen een redelijke termijn, uiterlijk binnen een maand, bij het eerste contact of
  bij de eerste verstrekking. -/
  opTijd : Bool := false
  /-- Art. 13 lid 4 en 14 lid 5 a: hij beschikt al over de informatie. -/
  alBekend : Bool := false
  /-- Art. 14 lid 5 b: inlichten is onmogelijk, vergt onevenredig veel inspanning of maakt het doel onmogelijk. -/
  onmogelijkOfOnevenredig : Bool := false
  /-- Art. 14 lid 5 b, slot: dan neemt hij wel passende maatregelen, "waaronder het openbaar maken van de informatie". -/
  openbaarGemaakt : Bool := false
  /-- Art. 14 lid 5 c en d: voorgeschreven bij wet met waarborgen, of een beroepsgeheim. -/
  voorgeschrevenOfGeheim : Bool := false
  deriving DecidableEq, Repr

/-- Art. 13 en 14: is aan de informatieplicht voldaan? -/
@[artikel "13" 1, artikel "13" 2, artikel "13" 4, artikel "14" 1, artikel "14" 2, artikel "14" 3, artikel "14" 5]
def Inlichting.voldaan (i : Inlichting) : Bool :=
  (i.volledig && i.opTijd) || i.alBekend ||
    (!i.bijBetrokkene && ((i.onmogelijkOfOnevenredig && i.openbaarGemaakt) || i.voorgeschrevenOfGeheim))

/-- **Wie zelf filmt, kan niet zeggen dat inlichten onmogelijk was.** Die uitzondering staat alleen in art. 14, voor wie de beelden van een ander
krijgt. -/
theorem art13_geenOnmogelijkheid (i : Inlichting) (hb : i.bijBetrokkene = true) (hk : i.alBekend = false) :
    i.voldaan = (i.volledig && i.opTijd) := by simp [Inlichting.voldaan, hb, hk]

/-- **Wie de beelden van een ander krijgt en niemand kan bereiken, moet de informatie openbaar maken.** Niets doen is niet genoeg. -/
theorem art14_openbaarmaken (p : Bool) :
    ({ bijBetrokkene := false, onmogelijkOfOnevenredig := true, openbaarGemaakt := p } : Inlichting).voldaan = p := by cases p <;> decide

/-- Waarom gegevens gewist moeten worden (art. 17 lid 1). -/
@[artikel "17" 1]
inductive Wisgrond where
  /-- a -/ | nietLangerNodig
  /-- b -/ | toestemmingIngetrokken (andereRechtsgrond : Bool)
  /-- c, met art. 21 lid 1. Bezwaar tegen direct marketing (art. 21 lid 2) kent geen afweging: daar is `dwingendeGronden` altijd onwaar. -/
  | bezwaar (dwingendeGronden : Bool)
  /-- d -/ | onrechtmatigVerwerkt
  /-- e -/ | wettelijkePlicht
  /-- f -/ | dienstAanKind
  deriving DecidableEq, Repr

@[artikel "17" 1]
def Wisgrond.geldt : Wisgrond → Bool
  | .toestemmingIngetrokken a => !a
  | .bezwaar d => !d
  | _ => true

/-- Art. 17 lid 1 en 3: moet er worden gewist? `nodig`: de verwerking is nodig voor een doel van lid 3, zoals de vrijheid van meningsuiting en
informatie (a) of een rechtsvordering (e). -/
@[artikel "17" 1, artikel "17" 3]
def art17_wissen (g : Wisgrond) (nodig : Bool := false) : Bool := g.geldt && !nodig

/-- **Ook een onrechtmatige opname hoeft niet weg zolang zij nodig is voor een rechtszaak.** -/
theorem art17_rechtszaak : art17_wissen .onrechtmatigVerwerkt = true ∧ art17_wissen .onrechtmatigVerwerkt (nodig := true) = false ∧
    art17_wissen (.toestemmingIngetrokken true) = false ∧ art17_wissen (.bezwaar true) = false ∧ art17_wissen (.bezwaar false) = true := by decide

end Wetgeving.AVG
