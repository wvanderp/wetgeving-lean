import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen

/-!
# Wetboek van Strafvordering, Boek 2, titel IV: beslissingen omtrent verdere vervolging (art. 242–256)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Art. 242 lid 1 en 2: kan nog van verdere vervolging worden afgezien of voorwaardelijk worden uitgesteld? Tot het onderzoek op de terechtzitting
begint, ook om redenen van algemeen belang. -/
@[artikel "242" 1, artikel "242" 2]
def art242_kanAfzien (onderzoekZittingBegonnen : Bool) : Bool := !onderzoekZittingBegonnen

/-- Art. 242 lid 3: gedragsvoorwaarden gaan samen met medewerking aan identificatie, als die er nog niet was. -/
@[artikel "242" 3]
def art242_identificatievoorwaarde (gedragsvoorwaarden alGebeurd : Bool) : Bool := gedragsvoorwaarden && !alGebeurd

/-- De gronden die in de kennisgeving van niet verdere vervolging worden vermeld (art. 247). -/
@[artikel "247"]
inductive Sepotgrond where
  /-- a. -/ | onbevoegdheid
  /-- b. -/ | vereniging
  /-- c. -/ | nietOntvankelijk
  /-- d. -/ | nietStrafbaar
  /-- e. -/ | onvoldoendeAanwijzing
  /-- Een andere grond, zoals het algemeen belang: geen vermelding voorgeschreven. -/ | algemeenBelang
  deriving DecidableEq, Repr

@[artikel "247"]
def Sepotgrond.vermelden (g : Sepotgrond) : Bool := g != .algemeenBelang

/-- **Wie om beleidsredenen niet wordt vervolgd, hoeft dat niet te lezen.** De verdachte ziet dan ook niet dat de zaak op zich haalbaar was. -/
theorem art247_beleidssepot : Sepotgrond.algemeenBelang.vermelden = false := rfl

/-- Art. 243: de kennisgeving van niet verdere vervolging. -/
@[artikel "243" 1, artikel "243" 3, artikel "243" 5]
structure Sepotbericht where
  schriftelijk : Bool
  betekend : Bool
  /-- Lid 5: er is een bevel van art. 12 of 13 gevraagd of gegeven. -/
  beklagLoopt : Bool := false
  /-- Lid 5: het gerechtshof heeft bewilligd. -/
  hofBewilligt : Bool := false
  deriving DecidableEq, Repr

@[artikel "243" 1, artikel "243" 3, artikel "243" 5]
def Sepotbericht.geldig (b : Sepotbericht) : Bool := b.schriftelijk && b.betekend && (!b.beklagLoopt || b.hofBewilligt)

/-- Wat de zaak kan laten eindigen als een kennisgeving van niet verdere vervolging (art. 243 lid 2). -/
@[artikel "243" 2]
inductive Bestuurlijk where
  | geen
  /-- Een bestuurlijke boete voor hetzelfde feit. -/
  | boeteOpgelegd
  /-- De mededeling dat geen boete volgt (art. 5:50 lid 2 onder a Awb). -/
  | mededelingGeenBoete
  deriving DecidableEq, Repr

@[artikel "243" 2]
def Bestuurlijk.alsKennisgeving (b : Bestuurlijk) : Bool := b != .geen

/-- Art. 243 lid 4: bij een misdrijf hoort de bekende rechtstreeks belanghebbende het onverwijld; dan loopt zijn beklagtermijn (art. 12k). -/
@[artikel "243" 4]
def art243_belanghebbende (misdrijf bekend : Bool) : Bool := misdrijf && bekend

/-- Waardoor de verdachte in beginsel niet opnieuw kan worden vervolgd (art. 246, 255 en 255a). -/
@[artikel "255" 1, artikel "255a" 1, artikel "255a" 2]
inductive Afdoening where
  | buitenvervolgingstelling
  /-- De beschikking dat de zaak is geëindigd (art. 29f). -/
  | beschikkingGeeindigd
  /-- Betekende kennisgeving van niet verdere vervolging; `voortzetbaar`: het geval van art. 246 lid 2 (ander gerecht, vereniging). -/
  | kennisgeving (voortzetbaar : Bool)
  /-- Een volledig uitgevoerde of ingetrokken strafbeschikking. -/
  | strafbeschikking
  deriving DecidableEq, Repr

/-- Art. 246, 255 lid 1 en 255a lid 1–2: kan voor hetzelfde feit opnieuw worden vervolgd? `bevel12i`: het hof beveelt vervolging. Nieuwe bezwaren
helpen bij een strafbeschikking niet. -/
@[artikel "246" 1, artikel "246" 2, artikel "255" 1, artikel "255a" 1, artikel "255a" 2]
def Afdoening.opnieuwVervolgen (nieuweBezwaren bevel12i : Bool) : Afdoening → Bool
  | .buitenvervolgingstelling | .beschikkingGeeindigd => nieuweBezwaren
  | .kennisgeving voortzetbaar => nieuweBezwaren || bevel12i || voortzetbaar
  | .strafbeschikking => bevel12i

/-- **Wie zijn strafbeschikking heeft betaald, staat sterker dan wie is vrijgesteld van vervolging.** Ook met nieuw bewijs kan hij niet meer worden
gedagvaard. -/
theorem art255a_sterker : Afdoening.strafbeschikking.opnieuwVervolgen true false = false ∧
    Afdoening.buitenvervolgingstelling.opnieuwVervolgen true false = true := by decide

/-- Art. 255 lid 2: een nieuw bezwaar is een verklaring of stuk dat later bekend werd of nog niet was onderzocht. -/
@[artikel "255" 2]
def art255_nieuwBezwaar (verklaringOfStuk laterBekend nietOnderzocht : Bool) : Bool := verklaringOfStuk && (laterBekend || nietOnderzocht)

/-- Art. 255 lid 3 en 4: dagvaarden kan dan pas na een nieuw opsporingsonderzoek, met machtiging van de rechter-commissaris. -/
@[artikel "255" 3, artikel "255" 4]
def art255_dagvaarden (nieuwBezwaar machtigingRC opsporingsonderzoek : Bool) : Bool := nieuwBezwaar && machtigingRC && opsporingsonderzoek

/-- Art. 255a lid 3: een dagvaarding voor een feit uit een strafbeschikking stopt de tenuitvoerlegging daarvan. -/
@[artikel "255a" 3]
def art255a_uitvoerbaar (gedagvaard : Bool) : Bool := !gedagvaard

/-- Art. 256: vormverzuim in het voorbereidend onderzoek: herstel zoals in art. 199, en na het begin van de zitting geen nietigheid meer. Andere
gevolgen regelt art. 359a. -/
@[artikel "256" 1, artikel "256" 2]
def art256_nietigheid (onderzoekZittingBegonnen : Bool) : Bool := !onderzoekZittingBegonnen

end Wetgeving.WetboekVanStrafvordering
