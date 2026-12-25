import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.BestuurlijkeLus
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Getuigen
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Vooronderzoek

/-!
# Awb, afdeling 8.2.5: onderzoek ter zitting

Bron: BWBR0005537, toestand 2026-12-17. Art. 8:56–8:65.
<https://wetten.overheid.nl/BWBR0005537/2026-12-17>

De termijnen in deze afdeling tellen terug vanaf de zitting. De Algemene termijnenwet verlengt zulke termijnen niet; er
is dus geen verschuiving voor weekend of feestdag.
-/

namespace Wetgeving.Awb

/-- De uitnodiging voor de zitting (art. 8:56). -/
@[artikel "8:56"]
structure Zittingsuitnodiging where
  uitgenodigd : Dag
  plaatsEnTijdstip : Bool
  /-- Art. 8:58 lid 2: gewezen op de mogelijkheid nadere stukken in te dienen. -/
  gewezenOpStukken : Bool
  /-- Art. 8:60 lid 4: gewezen op de mogelijkheid getuigen en deskundigen mee te brengen. -/
  gewezenOpGetuigen : Bool
  deriving DecidableEq, Repr

/-- Art. 8:56, 8:58 lid 2 en 8:60 lid 4: ten minste drie weken tevoren en volledig. `versneld`: bij versnelde
behandeling geldt art. 8:56 niet (art. 8:52 lid 3). -/
@[artikel "8:52" 3, artikel "8:56", artikel "8:58" 2, artikel "8:60" 4]
def Zittingsuitnodiging.inOrde (u : Zittingsuitnodiging) (zitting : Dag) (versneld : Bool := false) : Bool :=
  versneld || (u.plaatsEnTijdstip && u.gewezenOpStukken && u.gewezenOpGetuigen &&
    decide (u.uitgenodigd + weken 3 ≤ zitting))

/-! ## Geen zitting (art. 8:57 en 8:64 lid 5) -/

/-- Art. 8:57 lid 1 en 8:64 lid 5: de (nadere) zitting kan achterwege blijven als partijen op hun recht zijn gewezen en
geen van hen binnen een redelijke termijn zei daarvan gebruik te willen maken. Zwijgen is dus genoeg. -/
@[artikel "8:57" 1, artikel "8:64" 5]
def zittingKanAchterwege (gewezenOpRecht redelijkeTermijnVerstreken : Bool) (partijenWillenGehoord : List Bool) :
    Bool :=
  gewezenOpRecht && redelijkeTermijnVerstreken && !partijenWillenGehoord.any id

/-- Eén partij die gehoord wil worden, houdt de zitting in stand. -/
theorem zittingKanAchterwege_eenPartij (g t : Bool) (l : List Bool) (h : true ∈ l) :
    zittingKanAchterwege g t l = false := by
  have : l.any id = true := List.any_eq_true.mpr ⟨true, h, rfl⟩
  simp [zittingKanAchterwege, this]

/-- Art. 8:57 lid 2: na een bestuurlijke lus kan een nadere zitting achterwege blijven, ook zonder toestemming. "Tenzij
partijen daardoor kunnen worden benadeeld" staat in onderdeel d en is alleen daar toegepast; het kan ook voor a–c
bedoeld zijn. -/
@[artikel "8:57" 2]
def nadereZittingKanAchterwege (reedsTerZitting : Bool) (partijenBenadeeld : Bool) (e : Luseinde) : Bool :=
  reedsTerZitting && match e with
    | .zienswijzetermijnVerstreken _ => !partijenBenadeeld
    | .geenGebruik _ | .hersteltermijnVerstreken _ | .zienswijzenOntvangen _ => true

/-- Art. 8:57 lid 3 en 8:65 lid 1: de rechter sluit het onderzoek als er geen (nadere) zitting komt, of als hij het
onderzoek ter zitting voltooid vindt. -/
@[artikel "8:57" 3, artikel "8:65" 1]
def onderzoekSluiten (zittingAchterwege voltooid : Bool) : Bool := zittingAchterwege || voltooid

/-! ## Stukken, getuigen en deskundigen (art. 8:58–8:60a) -/

/-- Art. 8:58 lid 1 en 8:60a lid 1: tot tien dagen voor de zitting kunnen partijen nadere stukken indienen, en de
Europese Commissie en de ACM opmerkingen. -/
@[artikel "8:58" 1, artikel "8:60a" 1]
def art8_58_opTijd (ingediend zitting : Dag) : Bool := decide (ingediend + 10 ≤ zitting)

/-- Art. 8:59: de rechter kan een partij oproepen in persoon te verschijnen, of in persoon of bij gemachtigde. -/
@[artikel "8:59"]
inductive Verschijningswijze where
  | inPersoon | inPersoonOfGemachtigde
  deriving DecidableEq, Repr

/-- Art. 8:59 met 8:27: de opgeroepen partij is verschenen zoals het moest. -/
@[artikel "8:27" 1, artikel "8:59"]
def Verschijningswijze.verschenen (w : Verschijningswijze) (zelf gemachtigde : Bool) : Bool :=
  zelf || (w == .inPersoonOfGemachtigde && gemachtigde)

/-- Een getuige of deskundige die een partij zelf inschakelt (art. 8:60 lid 4). -/
@[artikel "8:60" 4]
structure EigenGetuige where
  /-- Meegebracht, of opgeroepen per aangetekende brief of deurwaardersexploot. -/
  meegebrachtOfFormeelOpgeroepen : Bool
  /-- De dag waarop dit met naam en woonplaats aan de rechter en de andere partijen is gemeld. -/
  gemeld : Option Dag
  /-- Art. 8:63 lid 2: horen kan redelijkerwijs niet bijdragen aan de beoordeling van de zaak (oordeel). -/
  kanNietBijdragen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 8:60 lid 4 en 8:63 lid 2: moet de rechter deze getuige of deskundige horen? Niet als hij te laat is gemeld, of
als horen niets kan bijdragen. -/
@[artikel "8:60" 4, artikel "8:63" 2]
def EigenGetuige.moetHoren (g : EigenGetuige) (zitting : Dag) : Bool :=
  g.meegebrachtOfFormeelOpgeroepen && (g.gemeld.any fun d => decide (d + 10 ≤ zitting)) && !g.kanNietBijdragen

/-- Art. 8:60 lid 1 en 3 en 8:60a lid 2: wie de rechter oproept of benoemt, en de autoriteit die mondeling opmerkingen
komt maken, wordt zoveel mogelijk in de uitnodiging genoemd. -/
@[artikel "8:60" 1, artikel "8:60" 3, artikel "8:60a" 2]
def art8_60_lid3_voldaan (vermeldingMogelijk vermeld : Bool) : Bool := !vermeldingMogelijk || vermeld

/-- Art. 8:63 lid 3: roept de rechter een niet verschenen getuige of deskundige van een partij op, dan schorst hij het
onderzoek ter zitting. -/
@[artikel "8:63" 3]
def art8_63_lid3_schorsen (doorPartijOpgeroepen verschenen rechterRoeptOp : Bool) : Bool :=
  doorPartijOpgeroepen && !verschenen && rechterRoeptOp

/-- Art. 8:63 lid 1: mag deze persoon bij het verhoor van een ander zijn? Een getuige volgens art. 179 lid 1 Rv; voor een deskundige geldt dat lid
niet. -/
@[artikel "8:63" 1]
def art8_63_lid1_magErbijZijn (rol : Procesdeelnemer) (m : WetboekVanBurgerlijkeRechtsvordering.Medegetuige) : Bool :=
  rol != .getuige || m.magErbijZijn

/-- **De deskundige mag de getuigen horen voordat hij zelf aan de beurt is; een andere getuige niet.** -/
theorem art8_63_deskundigeLuistertMee : art8_63_lid1_magErbijZijn .deskundige { gehoord := false } = true ∧
    art8_63_lid1_magErbijZijn .getuige { gehoord := false } = false := ⟨rfl, rfl⟩

/-! ## Leiding, openbaarheid en verslag (art. 8:61 en 8:62) -/

/-- Wie een proces-verbaal van de zitting wil (art. 8:61 lid 3). -/
@[artikel "8:61" 3]
inductive ProcesVerbaalVerzoek where
  /-- a: de rechter ambtshalve. -/
  | rechterAmbtshalve
  /-- a: een partij, van wie de rechter het verzoek toewees omdat zij er belang bij heeft. -/
  | partij (belang toegewezen : Bool)
  /-- b: de hogerberoepsrechter of de Hoge Raad. -/
  | hogereRechter
  deriving DecidableEq, Repr

/-- Art. 8:61 lid 2 en 3: aantekening houdt de griffier altijd; een proces-verbaal alleen in deze gevallen. -/
@[artikel "8:61" 2, artikel "8:61" 3]
def ProcesVerbaalVerzoek.opmaken : ProcesVerbaalVerzoek → Bool
  | .rechterAmbtshalve | .hogereRechter => true
  | .partij belang toegewezen => belang && toegewezen

/-- Art. 8:61 lid 10: partijen krijgen het alleen als het op grond van onderdeel a is gemaakt. Op verzoek van de hogere
rechter gemaakt, krijgen zij het via diens griffier (art. 8:107 lid 3). -/
@[artikel "8:61" 10]
def ProcesVerbaalVerzoek.naarPartijen : ProcesVerbaalVerzoek → Bool
  | .rechterAmbtshalve | .partij _ _ => true
  | .hogereRechter => false

/-- De inhoud van het proces-verbaal van de zitting (art. 8:61 lid 4–7). -/
@[artikel "8:61" 4, artikel "8:61" 5, artikel "8:61" 6, artikel "8:61" 7]
structure Zittingsverslag where
  vorm : ProcesVerbaal
  /-- Lid 4: de rechters, partijen, vertegenwoordigers, helpers, getuigen, deskundigen en tolken. -/
  namen : Bool
  /-- Lid 5: wat op de zitting over de zaak is voorgevallen. -/
  voorgevallen : Bool
  /-- Lid 7: pleitnotities kunnen worden aangehecht, maar dat hoeft niet. -/
  pleitnotitiesAangehecht : Bool := false
  deriving DecidableEq, Repr

@[artikel "8:61" 4, artikel "8:61" 5, artikel "8:61" 6]
def Zittingsverslag.inOrde (z : Zittingsverslag) : Bool := z.vorm.inOrde && z.namen && z.voorgevallen

/-- Een verklaring die geheel wordt opgenomen (art. 8:61 lid 8). -/
@[artikel "8:61" 8]
structure VolledigeVerklaring where
  opSchriftGesteld : Bool
  voorgelezen : Bool
  /-- Gewenste wijzigingen zijn op schrift gesteld en voorgelezen. -/
  wijzigingenVerwerkt : Bool := true
  ondertekend : Bool
  /-- Is er niet ondertekend, dan staat de reden erin. -/
  redenVermeld : Bool := false
  deriving DecidableEq, Repr

@[artikel "8:61" 8]
def VolledigeVerklaring.inOrde (v : VolledigeVerklaring) : Bool :=
  v.opSchriftGesteld && v.voorgelezen && v.wijzigingenVerwerkt && (v.ondertekend || v.redenVermeld)

/-- Art. 8:61 lid 9: verving een opname het proces-verbaal (art. 8:36e), dan kan de hogere rechter een schriftelijke
weergave vragen. -/
@[artikel "8:61" 9]
def art8_61_lid9_weergave (opnameVervangt gevraagdDoorHogereRechter : Bool) : Bool :=
  opnameVervangt && gevraagdDoorHogereRechter

/-- Art. 8:61 lid 1: de voorzitter leidt de zitting; in een enkelvoudige kamer is dat de rechter zelf (art. 8:11). -/
@[artikel "8:61" 1]
def art8_61_lid1_leidt (k : Bestuurskamer) (voorzitter : Bool) : Bool :=
  art8_11_heeftVoorzittersbevoegdheid k voorzitter

/-- Gronden om de deuren te sluiten (art. 8:62 lid 2). -/
@[artikel "8:62" 2]
inductive Sluitingsgrond where
  | openbareOrdeOfGoedeZeden      -- a
  | veiligheidStaat               -- b
  | minderjarigenOfLevenssfeer    -- c
  | goedeRechtspleging            -- d
  deriving DecidableEq, Repr

/-- Art. 8:62: de zitting is openbaar, tenzij de rechter op een van deze gronden de deuren sluit. De uitspraak blijft
altijd openbaar (art. 8:78). -/
@[artikel "8:62" 1, artikel "8:62" 2]
def zittingOpenbaar (gesloten : Option Sluitingsgrond) : Bool := gesloten.isNone

/-! ## Schorsen en sluiten (art. 8:64 en 8:65) -/

/-- Hoe het na een schorsing verdergaat (art. 8:64 lid 1, 3 en 4). -/
@[artikel "8:64" 1, artikel "8:64" 3, artikel "8:64" 4]
inductive NaSchorsing where
  /-- Lid 3: de hoofdregel. -/
  | standWaarinHetWas
  /-- Lid 4: de zitting begint opnieuw. -/
  | opnieuw
  /-- Lid 1: het vooronderzoek wordt hervat. -/
  | vooronderzoek
  deriving DecidableEq, Repr

/-- Art. 8:64 lid 1, 3 en 4: zonder andere beslissing gaat de zaak verder waar zij was. -/
@[artikel "8:64" 1, artikel "8:64" 3, artikel "8:64" 4]
def naSchorsing (bepaald : Option NaSchorsing) : NaSchorsing := bepaald.getD .standWaarinHetWas

/-- Art. 8:64 lid 2: het tijdstip van de nadere zitting is bij de schorsing bepaald, of zo spoedig mogelijk daarna, en
is aan partijen gemeld. -/
@[artikel "8:64" 2]
def art8_64_lid2_voldaan (bijSchorsingBepaald zoSpoedigMogelijkBepaald gemeld : Bool) : Bool :=
  bijSchorsingBepaald || (zoSpoedigMogelijkBepaald && gemeld)

/-- Art. 8:65: de zitting is goed gesloten: partijen kregen het laatste woord en hoorden wanneer de uitspraak komt. -/
@[artikel "8:65" 2, artikel "8:65" 3]
def art8_65_sluitingInOrde (laatsteWoordAangeboden uitspraakdatumGemeld : Bool) : Bool :=
  laatsteWoordAangeboden && uitspraakdatumGemeld

end Wetgeving.Awb
