import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H02.Taken

/-!
# Wiv 2017, hoofdstuk 5: kennisneming van verwerkte gegevens (art. 74–85)

Bron: zie `H01/Begrippen.lean`.

Wie wil weten wat een dienst over hem heeft, vraagt het de minister. De belangrijkste weigeringsgrond is die van art. 82: de
dienst mag geen actueel kennisniveau prijsgeven, en ook niet dat er niets is.
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-! ## Art. 76, 78 en 80: termijnen -/

/-- Art. 76 lid 1 en 80 lid 1: de termijn om te beslissen: drie maanden, met verdaging vier weken langer. Verdagen kan alleen
met een gemotiveerde mededeling vóór het einde van de drie maanden. -/
@[artikel "76" 1, artikel "80" 1]
def beslistermijn (ontvangen : Dag) (verdaagdOp : Option Dag) : Dag :=
  let eerste := (Termijn.maanden 3).eind ontvangen
  if verdaagdOp.any fun v => decide (v ≤ eerste) then eerste + weken 4 else eerste

/-- Art. 76 lid 2 en 80 lid 2: na toewijzing kan de aanvrager binnen vier weken na bekendmaking de gegevens zien. -/
@[artikel "76" 2, artikel "80" 2]
def kennisnemingVoor (bekendgemaakt : Dag) : Dag := bekendgemaakt + weken 4

/-- **Van aanvraag tot inzage kan het ruim vijf maanden duren.** Een aanvraag van 9 februari 2024 met de volle verdaging
leidt uiterlijk op 4 juli tot inzage. Wie te laat verdaagt, wint niets. -/
theorem art76_langste :
    kennisnemingVoor (beslistermijn (Datum.nr ⟨2024, 2, 9⟩) (some (Datum.nr ⟨2024, 5, 9⟩))) = Datum.nr ⟨2024, 7, 4⟩ ∧
      beslistermijn (Datum.nr ⟨2024, 2, 9⟩) (some (Datum.nr ⟨2024, 5, 10⟩)) = Datum.nr ⟨2024, 5, 9⟩ := by decide +kernel

/-- Wie een aanvraag doet en over wie (art. 76 lid 1 en 79 lid 1). -/
@[artikel "76" 1, artikel "79" 1]
inductive Betrokkene where
  | zelf
  /-- Een overleden echtgenoot, geregistreerd partner, kind of ouder. -/
  | overledenNaaste
  /-- Een andere overledene, bijvoorbeeld een broer, zus of grootouder. -/
  | andereOverledene
  | levendeAnder
  deriving DecidableEq, Repr

/-- De aanvraag om persoonsgegevens. -/
@[artikel "76", artikel "79"]
structure Persoonsaanvraag where
  over : Betrokkene
  /-- Art. 76 lid 3: de identiteit is deugdelijk vastgesteld. -/
  identiteitVastgesteld : Bool
  /-- Art. 79 lid 2: namen, geboorte, overlijden en de hoedanigheid van de overledene. -/
  gegevensOverledene : Bool := false
  deriving DecidableEq, Repr

/-- Art. 76 lid 1 en 3 en 79: wordt de aanvraag inhoudelijk behandeld? Een aanvraag over een levende ander of een verder
familielid is niet ontvankelijk (art. 79 lid 3). -/
@[artikel "76" 1, artikel "76" 3, artikel "79" 1, artikel "79" 2, artikel "79" 3]
def Persoonsaanvraag.ontvankelijk (a : Persoonsaanvraag) : Bool :=
  a.identiteitVastgesteld && match a.over with
    | .zelf => true
    | .overledenNaaste => a.gegevensOverledene
    | _ => false

/-- **Kleinkinderen en broers of zussen krijgen niets.** Zij kunnen geen dossier van een overleden familielid opvragen. -/
theorem art79_kring (i g : Bool) : (Persoonsaanvraag.mk .andereOverledene i g).ontvankelijk = false := by
  cases i <;> cases g <;> rfl

/-! ## Art. 77 en 78 -/

/-- Art. 77: een verklaring van de betrokkene bij de gegevens. Zij gaat pas weg samen met de gegevens zelf (lid 3). -/
@[artikel "77" 1, artikel "77" 2, artikel "77" 3]
def art77_verklaringBewaard (kennisGenomen overgelegd gegevensVernietigd : Bool) : Bool :=
  kennisGenomen && overgelegd && !gegevensVernietigd

/-- Zonder kennisneming is er geen verklaring: wie een afwijzing krijgt, kan ook geen kanttekening bij zijn gegevens laten
voegen. -/
theorem art77_alleenNaInzage (o v : Bool) : art77_verklaringBewaard false o v = false := by cases o <;> cases v <;> rfl

/-- Inzage in de personeels- en salarisadministratie (art. 78). -/
@[artikel "78"]
structure Personeelsinzage where
  werkzaamOfGeweest : Bool
  /-- Lid 2: de gegevens kunnen geheime bronnen verraden. -/
  zichtOpGeheimeBron : Bool := false
  /-- Lid 3: het hoofd bepaalde dat alleen de betrokkene zelf mag kijken. -/
  alleenPersoonlijk : Bool := false
  viaGemachtigde : Bool := false
  deriving DecidableEq, Repr

@[artikel "78" 1, artikel "78" 2, artikel "78" 3]
def Personeelsinzage.toegestaan (p : Personeelsinzage) : Bool :=
  p.werkzaamOfGeweest && !p.zichtOpGeheimeBron && !(p.alleenPersoonlijk && p.viaGemachtigde)

/-- **Ook een medewerker ziet geen gegevens die een bron verraden**, en dat hangt niet af van hun ouderdom, anders dan bij
art. 82. -/
theorem art78_bron (p : Personeelsinzage) (h : p.zichtOpGeheimeBron = true) : p.toegestaan = false := by
  simp [Personeelsinzage.toegestaan, h]

/-- Art. 78 lid 1 en 5: uiterste dag voor inzage (vier weken) en voor het antwoord op een verzoek om correctie (zes weken). -/
@[artikel "78" 1, artikel "78" 4, artikel "78" 5]
def art78_termijn (ontvangen : Dag) (correctie : Bool) : Dag := ontvangen + weken (if correctie then 6 else 4)

/-- Een (oud-)medewerker is veel sneller aan de beurt dan een ander: vier weken tegen drie maanden. -/
theorem art78_sneller : art78_termijn (Datum.nr ⟨2024, 2, 9⟩) false < beslistermijn (Datum.nr ⟨2024, 2, 9⟩) none ∧
    art78_termijn 0 true = 42 := by decide +kernel

/-! ## Art. 82 en 83: persoonsgegevens weigeren -/

/-- Gegevens die in het kader van een onderzoek zijn verwerkt. -/
@[artikel "82" 1]
structure Onderzoeksgegeven where
  verwerkt : Dag
  /-- 2°: sindsdien zijn in verband met hetzelfde onderzoek nieuwe gegevens verwerkt. -/
  nieuweSindsdien : Bool
  /-- 3°: relevant voor enig lopend onderzoek. -/
  relevantVoorLopend : Bool
  deriving DecidableEq, Repr

/-- Art. 82 lid 1 onder a, 1°–3°: is het gegeven oud genoeg om te laten zien? Alle drie de eisen gelden. -/
@[artikel "82" 1]
def Onderzoeksgegeven.vrij (g : Onderzoeksgegeven) (dag : Dag) : Bool :=
  decide ((Termijn.jaren 5).eind g.verwerkt < dag) && !g.nieuweSindsdien && !g.relevantVoorLopend

/-- Art. 82 lid 1 en 83: moet de aanvraag worden afgewezen? Ja als er niets is (b), of als een gegeven niet vrij is (a).
Interpretatiekeuze: één gegeven dat niet vrij is, blokkeert hier de hele aanvraag; in de andere lezing alleen dat gegeven. -/
@[artikel "82" 1, artikel "83"]
def art82_afwijzen (gegevens : List Onderzoeksgegeven) (dag : Dag) : Bool := gegevens.isEmpty || gegevens.any (!·.vrij dag)

/-- De gronden die een afwijzing noemt (art. 82 lid 2). -/
@[artikel "82" 2]
inductive Afwijzingsgrond where
  | gegevensVerwerktInOnderzoek | geenGegevens
  deriving DecidableEq, Repr

/-- Art. 82 lid 1 en 2: wat de aanvrager te horen krijgt. Bij een afwijzing altijd alle gronden, in algemene termen; `none`:
geen afwijzing op deze grond. -/
@[artikel "82" 1, artikel "82" 2]
def art82_antwoord (gegevens : List Onderzoeksgegeven) (dag : Dag) : Option (List Afwijzingsgrond) :=
  if art82_afwijzen gegevens dag then some [.gegevensVerwerktInOnderzoek, .geenGegevens] else none

/-- **Wie wordt onderzocht en wie onbekend is, krijgt hetzelfde antwoord.** Uit een afwijzing is dus niet af te leiden of er
een dossier is. -/
theorem art82_nietBevestigen (g : Onderzoeksgegeven) (l : List Onderzoeksgegeven) (dag : Dag) (h : g ∈ l) (hv
    : g.vrij dag = false) :
    art82_antwoord l dag = art82_antwoord [] dag := by
  have : l.any (!·.vrij dag) = true := List.any_eq_true.mpr ⟨g, h, by simp [hv]⟩
  simp [art82_antwoord, art82_afwijzen, this]

/-- **Wie alleen oude, afgesloten gegevens heeft, krijgt een ander antwoord dan wie onbekend is.** Pas dan verraadt de dienst
dat er iets was. -/
theorem art82_oud (l : List Onderzoeksgegeven) (dag : Dag) (hn : l ≠ []) (h : ∀ g ∈ l, g.vrij dag = true) :
    art82_antwoord l dag = none := by
  have : l.any (!·.vrij dag) = false := by rw [List.any_eq_false]; intro g hg; simp [h g hg]
  simp [art82_antwoord, art82_afwijzen, this, hn]

/-- "Meer dan 5 jaar geleden": precies vijf jaar is te kort. -/
theorem art82_vijfJaar :
    (Onderzoeksgegeven.mk (Datum.nr ⟨2019, 2, 9⟩) false false).vrij (Datum.nr ⟨2024, 2, 9⟩) = false ∧
      (Onderzoeksgegeven.mk (Datum.nr ⟨2019, 2, 9⟩) false false).vrij (Datum.nr ⟨2024, 2, 10⟩) = true := by decide +kernel

/-! ## Art. 84 en 85: andere gronden -/

/-- Art. 84 lid 1–3: waarom gegevens niet worden verstrekt. -/
@[artikel "84" 1, artikel "84" 2, artikel "84" 3]
inductive Weigeringsbelang where
  | eenheidVanDeKroon            -- lid 1 onder a
  | nationaleVeiligheid          -- lid 1 onder b
  /-- Lid 1 onder c: bedrijfsgegevens die vertrouwelijk aan de overheid zijn meegedeeld. Lid 3: bij milieu-informatie telt dit
  alleen als het belang ernstig wordt geschaad. -/
  | vertrouwelijkeBedrijfsgegevens (milieuInformatie ernstigGeschaad : Bool)
  | internationaleBetrekkingen   -- lid 2 onder a
  | economischeBelangenStaat     -- b
  | opsporingEnVervolging        -- c
  | inspectieEnToezicht          -- d
  | persoonlijkeLevenssfeer      -- e
  | andereConcurrentiegegevens   -- f
  | milieubescherming            -- g
  | beveiligingEnSabotage        -- h
  | functionerenStaat            -- i
  /-- j: onevenredige benadeling van een ander belang; niet bij milieu-informatie. -/
  | onevenredigeBenadeling (milieuInformatie : Bool)
  deriving DecidableEq, Repr

/-- Art. 84 lid 1: absolute gronden, zonder belangenafweging. -/
@[artikel "84" 1]
def Weigeringsbelang.absoluut : Weigeringsbelang → Bool
  | .eenheidVanDeKroon | .nationaleVeiligheid | .vertrouwelijkeBedrijfsgegevens _ _ => true
  | _ => false

/-- Art. 84 lid 1–3: moet worden geweigerd? `inGeding`: het belang wordt geraakt. `weegtZwaarder`: het belang van
verstrekking weegt er niet tegen op. -/
@[artikel "84" 1, artikel "84" 2, artikel "84" 3]
def Weigeringsbelang.weigeren (w : Weigeringsbelang) (inGeding weegtZwaarder : Bool) : Bool :=
  inGeding && match w with
    | .vertrouwelijkeBedrijfsgegevens milieu ernstig => !milieu || ernstig
    | .onevenredigeBenadeling milieu => weegtZwaarder && !milieu
    | w => w.absoluut || weegtZwaarder

/-- Bij nationale veiligheid is er niets af te wegen; bij de andere belangen beslist de afweging, en bij milieu-informatie
telt onderdeel j niet mee. -/
theorem art84_afweging (w : Weigeringsbelang) (h : w.absoluut = false) (z : Bool) :
    w.weigeren true false = false ∧ Weigeringsbelang.nationaleVeiligheid.weigeren true z = true ∧
      (Weigeringsbelang.onevenredigeBenadeling true).weigeren true z = false := by
  cases w <;> cases z <;> simp_all [Weigeringsbelang.weigeren, Weigeringsbelang.absoluut]

/-- **Milieu-informatie komt eerder vrij.** Vertrouwelijk meegedeelde bedrijfsgegevens blijven altijd geheim, zonder afweging;
gaat het over het milieu, dan alleen als het bedrijf er ernstig door wordt geschaad. -/
theorem art84_lid3_milieu (z e : Bool) :
    (Weigeringsbelang.vertrouwelijkeBedrijfsgegevens false e).weigeren true z = true ∧
      (Weigeringsbelang.vertrouwelijkeBedrijfsgegevens true e).weigeren true z = e := by cases z <;> cases e <;> decide

/-- De volgorde van art. 84 lid 5: voor persoonsgegevens eerst art. 82 (of 83), en alleen als dat niet leidt tot afwijzing de
gronden van art. 84. -/
@[artikel "82" 1, artikel "83", artikel "84" 1, artikel "84" 2, artikel "84" 5]
def persoonsgegevensGeweigerd (gegevens : List Onderzoeksgegeven) (dag : Dag) (belangen : List
    (Weigeringsbelang × Bool × Bool)) : Bool :=
  art82_afwijzen gegevens dag || belangen.any fun (w, g, z) => w.weigeren g z

/-- Art. 84 lid 4 en 5: hoort de commissie van toezicht van de afwijzing? Lid 4 geldt via lid 5 alleen voor persoonsgegevens
"voor zover een dergelijke aanvraag niet wordt afgewezen ingevolge artikel 82". -/
@[artikel "84" 4, artikel "84" 5]
def art84_lid4_melden (persoonsgegevens : Bool) (gegevens : List Onderzoeksgegeven) (dag : Dag) : Bool :=
  !persoonsgegevens || !art82_afwijzen gegevens dag

/-- **Van een weigering op grond van art. 82 hoort de commissie van toezicht niets.** Van alle andere weigeringen wel. -/
theorem art84_lid4_gat (l : List Onderzoeksgegeven) (dag : Dag) (h : art82_afwijzen l dag = true) :
    persoonsgegevensGeweigerd l dag [] = true ∧ art84_lid4_melden true l dag = false ∧ art84_lid4_melden false l dag = true := by
  simp [persoonsgegevensGeweigerd, art84_lid4_melden, h]

/-- Art. 85: persoonlijke beleidsopvattingen uit stukken voor intern beraad. -/
@[artikel "75", artikel "85"]
structure Beleidsopvatting where
  internBeraad : Bool
  /-- Lid 2: tot een persoon herleidbaar. -/
  herleidbaar : Bool
  /-- Lid 2: met het oog op een goede en democratische bestuursvoering. -/
  bestuursvoering : Bool
  instemming : Bool := false
  /-- Lid 3: advies van een ambtelijke of gemengde commissie, en het voornemen tot verstrekking was vóór het begin aan de
  leden bekend. -/
  adviescommissieVoorafBekend : Bool := false
  deriving DecidableEq, Repr

vereist WetOpenOverheid art "2.1" voor Beleidsopvatting omdat "art. 75: wat een document is"
vereist WetOpenOverheid art "5.2" voor Beleidsopvatting omdat "art. 75: intern beraad en persoonlijke beleidsopvatting"

/-- Art. 85 lid 1–3: mag de opvatting worden verstrekt? -/
@[artikel "85" 1, artikel "85" 2, artikel "85" 3]
def Beleidsopvatting.magVerstrekken (b : Beleidsopvatting) : Bool :=
  !b.internBeraad || b.adviescommissieVoorafBekend || (b.bestuursvoering && (!b.herleidbaar || b.instemming))

/-- Op naam alleen met instemming, tenzij de adviescommissie het vooraf wist. -/
theorem art85_opNaam (b : Beleidsopvatting) (h : b.magVerstrekken = true) (hi : b.internBeraad = true) (hh
    : b.herleidbaar = true) :
    b.instemming = true ∨ b.adviescommissieVoorafBekend = true := by
  obtain ⟨i, r, v, n, a⟩ := b
  cases i <;> cases r <;> cases v <;> cases n <;> cases a <;> simp_all [Beleidsopvatting.magVerstrekken]

/-! ## Art. 74, 80 en 81 -/

/-- Art. 74 en 157a: langs welke weg iemand gegevens van een dienst kan krijgen. De Wet open overheid geldt niet. -/
@[artikel "74", artikel "157a"]
inductive Kennisweg where
  /-- Verstrekt door de dienst zelf (§ 3.4). -/
  | verstrekking
  /-- Aanvraag volgens hoofdstuk 5. -/
  | aanvraagWiv
  | aanvraagWoo
  deriving DecidableEq, Repr

vereist WetOpenOverheid voor Kennisweg omdat "art. 157a: niet van toepassing"

@[artikel "74", artikel "157a"]
def Kennisweg.open_ : Kennisweg → Bool
  | .aanvraagWoo => false
  | _ => true

/-- Een Woo-verzoek is geen omweg: de enige aanvraag die kan, is die van hoofdstuk 5. -/
theorem art157a_geenOmweg : Kennisweg.aanvraagWoo.open_ = false ∧ Kennisweg.aanvraagWiv.open_ = true := by decide

/-- Art. 80 lid 1 en 3: een aanvraag om andere gegevens gaat over een bestuurlijke aangelegenheid: het beleid van een
bestuursorgaan, met voorbereiding en uitvoering. -/
@[artikel "80" 1, artikel "80" 3]
def art80_aanvraag (soort : Gegevenssoort) (overBeleidVanBestuursorgaan : Bool) : Bool :=
  soort == .andere && overBeleidVanBestuursorgaan

/-- Gegevens over een ander persoon kunnen niet via art. 80 worden gevraagd. -/
theorem art80_geenPersoonsgegevens (b : Bool) : art80_aanvraag (gegevenssoort true true) b = false := by cases b <;> decide

/-- Art. 81 lid 1: hoe de aanvrager kennis neemt. -/
@[artikel "81" 1]
inductive Kenniswijze where
  | kopieOfLetterlijkeInhoud | inzage | uittrekselOfSamenvatting | inlichtingen
  deriving DecidableEq, Repr

/-- Art. 81 lid 2 en 3: de minister houdt rekening met de voorkeur en het belang van de dienst; een vergoeding kan alleen
voor kopieën, uittreksels en samenvattingen. -/
@[artikel "81" 1, artikel "81" 2, artikel "81" 3]
def Kenniswijze.vergoedingMogelijk : Kenniswijze → Bool
  | .kopieOfLetterlijkeInhoud | .uittrekselOfSamenvatting => true
  | _ => false

vereist WetOpenOverheid art "8.6" voor Kenniswijze.vergoedingMogelijk omdat "art. 81 lid 3: regels over de vergoeding"

/-- Inzage is altijd gratis. -/
theorem art81_inzageGratis : Kenniswijze.inzage.vergoedingMogelijk = false := rfl

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
