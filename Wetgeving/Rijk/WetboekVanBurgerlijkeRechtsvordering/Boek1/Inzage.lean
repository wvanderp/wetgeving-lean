import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Getuigen

/-!
# Wetboek van Burgerlijke Rechtsvordering, art. 194–196 en 200: inzage en voorlopig bewijs

Bron: BWBR0001827, toestand 2026-07-14.
<https://wetten.overheid.nl/BWBR0001827/2026-07-14>
-/

namespace Wetgeving.WetboekVanBurgerlijkeRechtsvordering

/-- Een verzoek om inzage, afschrift of uittreksel van bepaalde gegevens over een rechtsbetrekking (art. 194). -/
@[artikel "194" 1, artikel "194" 2, artikel "194" 3, artikel "194" 4]
structure Inzageverzoek where
  /-- De verzoeker is partij bij de rechtsbetrekking waarover de gegevens gaan. -/
  verzoekerIsPartij : Bool
  /-- Het gaat om "bepaalde gegevens". -/
  bepaaldeGegevens : Bool
  voldoendeBelang : Bool
  /-- Wie de gegevens heeft, is zelf ook partij bij de rechtsbetrekking. -/
  houderIsPartij : Bool
  /-- Lid 2 onder a: de houder heeft een verschoningsrecht van art. 165 lid 2. -/
  verschoningsrecht : Bool := false
  /-- Lid 2 onder b (oordeel). -/
  gewichtigeRedenen : Bool := false
  /-- Lid 3: het is publieke informatie (art. 2.1 Woo). -/
  publiekeInformatie : Bool := false
  /-- Lid 3: de Woo verplicht niet tot verstrekken. -/
  wooHoeftNiet : Bool := false
  /-- Lid 4: het zijn persoonsgegevens van de verzoeker zelf. -/
  eigenPersoonsgegevens : Bool := false
  deriving DecidableEq, Repr

/-- Art. 194: moet de houder de gegevens geven? Voor eigen persoonsgegevens geldt het artikel niet (lid 4). -/
@[artikel "194" 1, artikel "194" 2, artikel "194" 3, artikel "194" 4]
def Inzageverzoek.moetGeven (v : Inzageverzoek) : Bool :=
  v.verzoekerIsPartij && v.bepaaldeGegevens && v.voldoendeBelang && !v.eigenPersoonsgegevens && !v.verschoningsrecht &&
    !v.gewichtigeRedenen && !(v.publiekeInformatie && !v.houderIsPartij && v.wooHoeftNiet)

vereist AVG art "15" voor Inzageverzoek.moetGeven omdat "art. 194 lid 4: inzage in de eigen persoonsgegevens"

/-- Art. 194 lid 2 onder a: het verschoningsrecht is dat van een getuige. -/
@[artikel "194" 2]
def Inzageverzoek.vanHouder (v : Inzageverzoek) (g : Getuige) : Inzageverzoek := { v with verschoningsrecht := g.kanZichVerschonen }

/-- **Wie over een zaak mag zwijgen, hoeft er ook geen stukken over te geven.** -/
theorem art194_zoalsGetuige (v : Inzageverzoek) (g : Getuige) (h : g.kanZichVerschonen = true) : (v.vanHouder g).moetGeven = false := by
  simp [Inzageverzoek.vanHouder, Inzageverzoek.moetGeven, h]

/-- **Voor je eigen persoonsgegevens is dit de verkeerde weg** (lid 4): daarvoor geldt de AVG. -/
theorem art194_eigenGegevens (v : Inzageverzoek) (h : v.eigenPersoonsgegevens = true) : v.moetGeven = false := by
  simp [Inzageverzoek.moetGeven, h]

/-- Hoe de rechter het recht afdwingt (art. 195 en 195a). -/
@[artikel "195" 1, artikel "195a" 1, artikel "195a" 2]
inductive Inzagebeslissing where
  /-- Art. 195 lid 1: een bevel aan de wederpartij. -/
  | bevelWederpartij
  /-- Art. 195a: een veroordeling van een derde, nadat ook die is opgeroepen. -/
  | veroordelingDerde
  | geen
  deriving DecidableEq, Repr

/-- Art. 195 lid 1 en 195a: wat de rechter op verzoek kan beslissen. -/
@[artikel "195" 1, artikel "195a" 1, artikel "195a" 2]
def Inzageverzoek.beslissing (v : Inzageverzoek) (allenOpgeroepen : Bool) : Inzagebeslissing :=
  if !v.moetGeven then .geen else if v.houderIsPartij then .bevelWederpartij else if allenOpgeroepen then .veroordelingDerde else .geen

/-- **Een derde wordt nooit veroordeeld zonder te zijn opgeroepen.** -/
theorem art195a_derdeGehoord (v : Inzageverzoek) (h : v.houderIsPartij = false) : v.beslissing false = .geen := by
  simp [Inzageverzoek.beslissing, h]

/-! ## Voorlopige bewijsverrichtingen (art. 196 en 200) -/

/-- De gronden om een voorlopige bewijsverrichting te weigeren (art. 196 lid 2; oordelen). -/
@[artikel "196" 2]
structure Weigeringsgronden where
  onvoldoendeBepaald : Bool := false
  onvoldoendeBelang : Bool := false
  strijdGoedeProcesorde : Bool := false
  misbruikVanBevoegdheid : Bool := false
  andereGewichtigeRedenen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 196: de rechter wijst het verzoek toe als de zaak nog niet op de rol staat en geen grond van lid 2 geldt. -/
@[artikel "196" 1, artikel "196" 2]
def art196_toewijzen (opRolIngeschreven : Bool) (w : Weigeringsgronden) : Bool := !opRolIngeschreven && w == {}

/-- **Toewijzen is de regel**: zonder een van de vijf gronden moet de rechter het verzoek toewijzen, en met één ervan mag hij het niet. -/
theorem art196_regel (w : Weigeringsgronden) : art196_toewijzen false w = false ↔ w.onvoldoendeBepaald = true ∨ w.onvoldoendeBelang = true ∨
    w.strijdGoedeProcesorde = true ∨ w.misbruikVanBevoegdheid = true ∨ w.andereGewichtigeRedenen = true := by
  obtain ⟨a, b, c, d, e⟩ := w
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- Wat voorlopig wordt gevraagd (art. 200). -/
@[artikel "200" 1, artikel "200" 2]
inductive Voorlopigbewijs where
  | inzage | getuigen | deskundigen | plaatsopneming
  deriving DecidableEq, Repr

/-- Art. 200: tot en met welke dag kan een hogere rechter worden gevraagd? Bij inzage altijd, bij de rest alleen als de rechter het openstelt. -/
@[artikel "200" 1, artikel "200" 2]
def Voorlopigbewijs.beroepTot (v : Voorlopigbewijs) (opengesteld : Bool) (uitspraak : Dag) : Option Dag :=
  if v == .inzage || opengesteld then AlgemeneTermijnenwet.einddag uitspraak (.weken 4) else none

/-- **Tegen een getuigenverhoor vooraf is geen beroep, tegen inzage wel.** De termijn is die van een kort geding. -/
theorem art200_inzage (u : Dag) : Voorlopigbewijs.getuigen.beroepTot false u = none ∧
    Voorlopigbewijs.inzage.beroepTot false u = AlgemeneTermijnenwet.einddag u (art339_termijn true) := ⟨rfl, rfl⟩

end Wetgeving.WetboekVanBurgerlijkeRechtsvordering
