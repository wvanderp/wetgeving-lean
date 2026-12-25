import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.BeslissingOpBezwaar
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Partijen
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H07.Toezicht

/-!
# Wiv 2017, hoofdstuk 8: geheimhouding (art. 135–139)

Bron: zie `H01/Begrippen.lean`. De strafbaarheid van schending staat in `Samenhang/Strafrecht.lean`. De regels voor de
rechter op Bonaire, Sint Eustatius en Saba (art. 137 lid 2) zijn gelijk aan die van lid 1 en hebben geen eigen definitie.
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-! ## Wie zwijgt (art. 135 en 136) -/

/-- Iemand met kennis uit de uitvoering van deze wet. -/
@[artikel "135" 1]
structure Geheimhouder where
  /-- Betrokken (geweest) bij de uitvoering; de plicht duurt voort (lid 1, slot). -/
  betrokkenGeweest : Bool
  kentVertrouwelijkKarakter : Bool
  redelijkerwijsMoetenVermoeden : Bool
  /-- Een ambtenaar; art. 136 geldt alleen voor hem. -/
  ambtenaar : Bool
  deriving DecidableEq, Repr

/-- Art. 135 lid 1: ieder die betrokken is, moet zwijgen, behalve als een wettelijk voorschrift tot bekendmaking verplicht. -/
@[artikel "135" 1]
def Geheimhouder.plicht (g : Geheimhouder) (voorschriftVerplicht : Bool) : Bool :=
  g.betrokkenGeweest && (g.kentVertrouwelijkKarakter || g.redelijkerwijsMoetenVermoeden) && !voorschriftVerplicht

/-- Aan wie iets wordt verteld. -/
@[artikel "136" 1, artikel "136" 2, artikel "108" 5]
inductive Toehoorder where
  /-- Art. 136 lid 1: een chef, direct of hogerop. -/
  | meerdere
  /-- Een rechter of ander orgaan dat hem als getuige of deskundige oproept. `ontheven`: de ministers die schriftelijk
  ontheven. -/
  | rechter (ontheven : List Minister)
  /-- Een afdeling van de commissie van toezicht (art. 108 lid 5). -/
  | commissieVanToezicht
  /-- Ieder ander. `ontslagenDoorMeerdere`: een chef hief de plicht op. -/
  | ander (ontslagenDoorMeerdere : Bool)
  deriving DecidableEq, Repr

/-- Art. 136 lid 2: ontheffing door Onze betrokken Minister en de minister van V&J samen. -/
@[artikel "136" 2]
def art136_lid2_ontheven (betrokken : Minister) (ontheven : List Minister) : Bool :=
  ontheven.contains betrokken && ontheven.contains .veiligheidEnJustitie

/-- Art. 135 en 136: mag deze persoon hier spreken? Voor een ambtenaar gelden uitzonderingen; ieder ander heeft er geen,
behalve tegenover de toezichthouder, waar art. 107 en 108 zelf tot spreken verplichten. -/
@[artikel "108" 5, artikel "135" 1, artikel "136" 1, artikel "136" 2, artikel "136" 3]
def Geheimhouder.magSpreken (g : Geheimhouder) (betrokken : Minister) (t : Toehoorder) : Bool :=
  !g.plicht (t == .commissieVanToezicht) || (g.ambtenaar && match t with
    | .meerdere => true
    | .rechter o => art136_lid2_ontheven betrokken o
    | .commissieVanToezicht => true
    | .ander o => o)

/-- **Voor de rechter zwijgt een AIVD'er zonder ontheffing, voor de toezichthouder spreekt hij.** Toestemming van zijn eigen
minister alleen is voor de rechter niet genoeg. -/
theorem geheimhouding_rechterOfToezicht (g : Geheimhouder) (d : Dienst) (h : g.plicht false = true) :
    g.magSpreken d.minister (.rechter [d.minister]) = false ∧ g.magSpreken d.minister .commissieVanToezicht = true ∧
      Zwijggrond.geheimhoudingWiv.gerechtvaardigd = false := by
  obtain ⟨a, b, c, e⟩ := g
  cases d <;> cases a <;> cases b <;> cases c <;> cases e <;> revert h <;> decide

/-! ## Stukken voor de bestuursrechter (art. 137) -/

/-- Wat er met een stuk gebeurt dat alleen voor de rechter was bedoeld. -/
@[artikel "137" 1]
inductive Stukkenlot where
  /-- De rechter kent het en de andere partij niet. -/
  | alleenRechter
  /-- Het komt gewoon in het geding. -/
  | inHetGeding
  /-- Het gaat terug; niemand gebruikt het. -/
  | teruggezonden
  deriving DecidableEq, Repr

/-- Art. 137 lid 1, met art. 8:29 Awb: vindt de rechter het beroep op geheimhouding onterecht, dan mag de minister het stuk
alsnog zonder voorbehoud geven; doet hij dat niet, dan gaat het terug. -/
@[artikel "137" 1, artikel "137" 3]
def art137_lot (a : Awb.Afschermverzoek) (alsnogZonderVoorbehoud : Bool) : Stukkenlot :=
  if a.gerechtvaardigd then .alleenRechter else if alsnogZonderVoorbehoud then .inHetGeding else .teruggezonden

/-- **De rechter kan geen staatsgeheim prijsgeven.** Ook als hij het voorbehoud onterecht vindt, ziet de andere partij het
stuk alleen als de minister dat zelf wil. Volgens art. 8:29 Awb blijft de plicht dan bestaan, en kan de rechter aan de
weigering gevolgen verbinden (art. 8:31 Awb). -/
theorem art137_geenDwang (a : Awb.Afschermverzoek) :
    (art137_lot a false ≠ .inHetGeding) ∧ (art137_lot a false = .teruggezonden → a.gevolg = .plichtBlijft) := by
  unfold art137_lot
  cases h : a.gerechtvaardigd <;> simp [Awb.Afschermverzoek.gevolg, h]

/-- Art. 137 lid 4 en 138 lid 1: hoe de stukken aan de rechter worden gegeven. Ter inzage is genoeg; afschriften mogen nooit. -/
@[artikel "137" 4, artikel "138" 1]
def art137_lid4_wijzeInOrde (overgelegdOfTerInzage afschriftGemaakt : Bool) : Bool := overgelegdOfTerInzage && !afschriftGemaakt

theorem art137_lid4_geenAfschrift (o : Bool) : art137_lid4_wijzeInOrde o true = false := by cases o <;> rfl

/-! ## De burgerlijke rechter (art. 138) -/

/-- De staat weigert in een civiele zaak stukken wegens gewichtige redenen; de rechter heeft ze vertrouwelijk gezien. -/
@[artikel "138" 1, artikel "138" 2, artikel "138" 3]
structure CivieleWeigering where
  gerechtvaardigd : Bool
  /-- Lid 2: de staat staat toe dat de rechter de stukken toch gebruikt. -/
  staatStaatToe : Bool := false
  /-- Lid 2: de wederpartij stemt in met een uitspraak mede op die stukken. -/
  wederpartijStemtIn : Bool := false
  /-- Lid 3 onder b: de staat blijft weigeren, ook al is de weigering niet gerechtvaardigd. -/
  staatVolhardt : Bool := false
  deriving DecidableEq, Repr

vereist WetboekVanBurgerlijkeRechtsvordering art "22" voor CivieleWeigering omdat "lid 1: bevel tot toelichting of overlegging"

/-- Hoe de zaak verdergaat. -/
@[artikel "138" 2, artikel "138" 3, artikel "138" 4]
inductive Civielvervolg where
  | uitspraakMedeOpGeheim
  /-- De rechter verzoekt zich te mogen verschonen; de stukken gaan terug naar de staat (lid 4). -/
  | verschoning
  /-- De stukken komen gewoon in het geding. -/
  | stukkenInGeding
  deriving DecidableEq, Repr

/-- Art. 138 lid 2–4. -/
@[artikel "138" 2, artikel "138" 3, artikel "138" 4]
def CivieleWeigering.vervolg (c : CivieleWeigering) : Civielvervolg :=
  if c.gerechtvaardigd then (if c.staatStaatToe && c.wederpartijStemtIn then .uitspraakMedeOpGeheim else .verschoning)
  else if c.staatVolhardt then .verschoning else .stukkenInGeding

vereist WetboekVanBurgerlijkeRechtsvordering art "40" voor CivieleWeigering.vervolg omdat "lid 3: het verzoek om verschoning"
vereist WetboekVanBurgerlijkeRechtsvordering art "41" voor CivieleWeigering.vervolg omdat "lid 3, slot"

/-- De rechter die geheime stukken heeft gezien, beslist alleen met instemming van beide kanten. Bij de bestuursrechter is
het net zo: zonder toestemming van de andere partij gaat de zaak naar een andere kamer. -/
theorem art138_beideKanten (c : CivieleWeigering) (h : c.gerechtvaardigd = true) (hw : c.wederpartijStemtIn = false) (woo b
    : Bool) :
    c.vervolg = .verschoning ∧ (Awb.Afschermverzoek.mk .alleenRechter true b (woo && !b) false false).gevolg = .andereKamer := by
  refine ⟨by simp [CivieleWeigering.vervolg, h, hw], ?_⟩
  cases woo <;> cases b <;> decide

/-! ## Bezwaar (art. 139) -/

/-- Art. 139, in afwijking van art. 7:13 lid 4 Awb: beslist de bezwaarcommissie hierover, of de minister zelf? Alleen de
geheimhouding van stukken (art. 7:4 lid 6 Awb) blijft bij de minister. -/
@[artikel "139"]
def art139_commissieBeslist (andersBepaald : Bool) (b : Awb.Art7_13_Beslissing) : Bool :=
  b != .geheimhouding && Awb.art7_13_lid4_commissieBeslist andersBepaald b

/-- Precies één bevoegdheid gaat van de commissie terug naar de minister. -/
theorem art139_verschil (a : Bool) (b : Awb.Art7_13_Beslissing) :
    art139_commissieBeslist a b ≠ Awb.art7_13_lid4_commissieBeslist a b ↔ b = .geheimhouding := by cases a <;> cases b <;> decide

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
