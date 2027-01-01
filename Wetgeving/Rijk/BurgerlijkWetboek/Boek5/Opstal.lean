import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Erfpacht

/-!
# Burgerlijk Wetboek Boek 5, titel 8: opstal (art. 5:101–5:105)

Bron: BWBR0005288, toestand 1 januari 2024. <https://wetten.overheid.nl/BWBR0005288/2024-01-01>

De retributie (art. 5:101 lid 3) is een `Grondrente`. Art. 5:104 verklaart regels van erfpacht van overeenkomstige toepassing; `Opstalrecht.opzegging` en `Opstalrecht.beding` rekenen ermee.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Een opstalrecht (art. 5:101 lid 1 en 2). -/
@[artikel "5:101" 1, artikel "5:101" 2]
structure Opstalrecht where
  opGrond : Object
  /-- Lid 2: verleend als afhankelijk van een ander recht op de onroerende zaak; `none`: zelfstandig. -/
  afhankelijkVan : Option Recht := none
  /-- Het recht loopt nog. -/
  loopt : Bool := true
  deriving DecidableEq, Repr

/-- Art. 5:101 lid 1 en 2: kan dit opstalrecht bestaan? Afhankelijk zijn kan van een ander zakelijk recht, huur of pacht. Leeskeuze: "een ander zakelijk recht" is een ander recht dan dit opstalrecht zelf, dus het kan ook een opstalrecht van iemand zijn. Andere lezing: alleen een ander soort recht; dan kan een opstalrecht niet van een opstalrecht afhangen. -/
@[artikel "5:101" 1, artikel "5:101" 2]
def Opstalrecht.mogelijk (o : Opstalrecht) : Bool := Recht.opstal.mogelijkOp o.opGrond &&
  o.afhankelijkVan.all fun r => art3_8_beperkt r || r == .appartementsrecht || r == .huur || r == .pacht

/-- **Een huurder kan zijn eigen schuur op gehuurde grond in eigendom hebben, een bruiklener niet op deze manier**: art. 5:101 lid 2 noemt alleen huur en pacht. Los opstal kan altijd, op onroerend goed. -/
theorem art5_101_huurderschuur : Opstalrecht.mogelijk ⟨voorbeeldPerceel, some .huur, true⟩ = true ∧ Opstalrecht.mogelijk ⟨voorbeeldPerceel, some .bruikleen, true⟩ = false ∧ Opstalrecht.mogelijk ⟨voorbeeldPerceel, none, true⟩ = true ∧
    Opstalrecht.mogelijk ⟨voorbeeldKraam, none, true⟩ = false := by decide

/-- **Ook een erfpachter, vruchtgebruiker, appartementseigenaar of pachter kan een opstalrecht krijgen dat aan zijn eigen recht vastzit** (art. 5:101 lid 2: "een ander zakelijk recht of … een recht van huur of pacht"), niet alleen een huurder. -/
theorem art5_101_lid2_anderRecht : ([.erfpacht, .vruchtgebruik, .appartementsrecht, .pacht].all fun r => Opstalrecht.mogelijk ⟨voorbeeldPerceel, some r, true⟩) = true := by decide

/-- **Draagt de huurder zijn huur over, dan gaat het opstalrecht op zijn schuur mee; een los verleend opstalrecht blijft bij hem** (art. 3:7 en 3:82). -/
theorem art5_101_lid2_volgtHuur : let schuur : Opstalrecht := ⟨voorbeeldPerceel, some .huur, true⟩; let los : Opstalrecht := ⟨voorbeeldPerceel, none, true⟩
    schuur.mogelijk = true ∧ art3_82_gaatMee .opstal true schuur.afhankelijkVan = true ∧ art3_82_gaatMee .opstal false schuur.afhankelijkVan = false ∧ art3_82_gaatMee .opstal true los.afhankelijkVan = false := by decide

/-- Art. 5:101 lid 1 en 5:105 lid 1: wie is eigenaar van het gebouw? Zolang het opstalrecht loopt de opstaller; daarna valt het van rechtswege aan de grondeigenaar (art. 5:20 lid 1 onder e). -/
@[artikel "5:101" 1, artikel "5:105" 1]
def Opstalrecht.gebouwVan (o : Opstalrecht) (opstaller grondeigenaar : String) : String :=
  if art5_20_lid1_vanGrondeigenaar (o.mogelijk && o.loopt) (.gebouwOfWerk true false) then grondeigenaar else opstaller

/-- **Eindigt het opstalrecht, dan is het huis op hetzelfde moment van de grondeigenaar, zonder notaris.** Opstal is de uitzondering waarvoor art. 5:20 "voor zover de wet niet anders bepaalt" schrijft. -/
theorem art5_105_vanRechtswege (o : Opstalrecht) (a b : String) (h : o.mogelijk = true) : Opstalrecht.gebouwVan { o with loopt := true } a b = a ∧ Opstalrecht.gebouwVan { o with loopt := false } a b = b := by
  have h1 : Opstalrecht.mogelijk { o with loopt := true } = true := h
  simp [Opstalrecht.gebouwVan, art5_20_lid1_vanGrondeigenaar, h1]

/-- Een bevoegdheid van de opstaller (art. 5:102 en 5:103). -/
@[artikel "5:102", artikel "5:103"]
inductive Opstalbevoegdheid where
  /-- Art. 5:102: gebouwen, werken en beplantingen gebruiken, aanbrengen en wegnemen. -/
  | gebouwen
  /-- Art. 5:103: iets met de grond zelf; `nodigVoorVolGenot`: nodig voor het volle genot van zijn recht. -/
  | grond (nodigVoorVolGenot : Bool)
  deriving DecidableEq, Repr

/-- Art. 5:102 en 5:103: heeft de opstaller de bevoegdheid? De akte kan beperken (gebouwen) of zelf regelen (grond). -/
@[artikel "5:102", artikel "5:103"]
def Opstalbevoegdheid.heeft (b : Opstalbevoegdheid) (akte : Option Bool) : Bool := match b with
  | .gebouwen => akte.getD true
  | .grond nodig => akte.getD nodig

/-- **De eigenaar van een schuur op andermans land mag erheen lopen, maar er geen moestuin omheen aanleggen**, als de akte niets zegt. Een erfpachter mag de grond juist gebruiken als een eigenaar (art. 5:89). -/
theorem art5_103_moestuin : (Opstalbevoegdheid.grond true).heeft none = true ∧ (Opstalbevoegdheid.grond false).heeft none = false ∧ Opstalbevoegdheid.gebouwen.heeft none = true ∧ Opstalbevoegdheid.gebouwen.heeft (some false) = false ∧
    (Erfpachtgebruik.alsEigenaar {}).mag none false = true := by decide

/-- De bepalingen over erfpacht die art. 5:104 noemt. -/
@[artikel "5:104" 1, artikel "5:104" 2]
inductive Erfpachtbepaling where
  | duur86 | opzegging87 | opzegtermijn88 | toestemming91 | hoofdelijkheid92 | onderrecht93 | verhuur94 | procederen95 | wijziging97 | doorlopen98
  deriving DecidableEq, Repr

/-- Art. 5:104: geldt de bepaling voor dit opstalrecht? Art. 5:92 en 5:95 altijd (lid 1), de andere alleen bij een zelfstandig recht (lid 2). -/
@[artikel "5:104" 1, artikel "5:104" 2]
def Opstalrecht.erfpachtregelGeldt (o : Opstalrecht) : Erfpachtbepaling → Bool
  | .hoofdelijkheid92 | .procederen95 => true
  | _ => o.afhankelijkVan.isNone

/-- Art. 5:104 lid 2: eindigt het opstalrecht door deze opzegging? Een zelfstandig recht volgens art. 5:87, 5:88 en 5:98, dus als bij erfpacht; `duur`: wat over de tijd is afgesproken. Voor een afhankelijk recht gelden die artikelen niet, en dan alleen als de bevoegdheid "bij de vestiging" aan deze partij is toegekend
(art. 3:81 lid 2 onder d, `toegekendBijVestiging`). -/
@[artikel "5:104" 2, artikel "3:81" 2]
def Opstalrecht.opzegging (o : Opstalrecht) (z : Erfpachtopzegging) (duur : Option Erfpachtduur := none) (toegekendBijVestiging : List OpzeggerBeperktRecht := []) : Bool :=
  if o.erfpachtregelGeldt .opzegging87 && o.erfpachtregelGeldt .opzegtermijn88 then z.geldig (o.erfpachtregelGeldt .doorlopen98 && duur.any (·.opzegbaarNaVerlenging z.grond.door z.op))
  else (Tenietgaan.opzegging z.grond.door toegekendBijVestiging).voltooid

/-- **Wie al een opstalrecht heeft, zoals voor een loods, kan een tweede krijgen dat daaraan vastzit, zoals voor de zonnepanelen** (art. 5:101 lid 2, gekozen lezing). Draagt hij het recht op de loods over, dan gaat dat op de panelen mee (art. 3:82). Is het afhankelijk, dan gelden de regels van erfpacht over opzegging en onderrechten (art. 5:87 en 5:93) er niet voor; die gelden
alleen voor een zelfstandig recht (art. 5:104 lid 2). -/
theorem art5_101_lid2_opstalOpOpstal (z : Erfpachtopzegging) : let panelen : Opstalrecht := ⟨voorbeeldPerceel, some .opstal, true⟩
    panelen.mogelijk = true ∧ panelen.gebouwVan "opstaller" "grondeigenaar" = "opstaller" ∧ art3_82_gaatMee .opstal true panelen.afhankelijkVan = true ∧ panelen.opzegging z = false ∧
    panelen.erfpachtregelGeldt .onderrecht93 = false ∧ Opstalrecht.erfpachtregelGeldt { panelen with afhankelijkVan := none } .onderrecht93 = true ∧ panelen.erfpachtregelGeldt .procederen95 = true :=
  ⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 5:104 lid 2 met 5:91: werkt een beding dat toestemming vraagt voor overdracht? -/
@[artikel "5:104" 2]
def Opstalrecht.beding (o : Opstalrecht) (inAkte : Bool) : Bool := o.erfpachtregelGeldt .toestemming91 && Erfpachtbeschikking.overdracht.bedingWerkt inAkte

/-- **Een opstalrecht dat aan de huur vastzit, is volgens de wet niet apart op te zeggen**, ook niet bij twee jaar achterstand: het volgt de huur (art. 3:7). Alleen als de akte van vestiging iemand die bevoegdheid geeft, kan die het (art. 3:81 lid 2 onder d). Hoofdelijk aansprakelijk voor de retributie is men altijd. -/
theorem art5_104_afhankelijk (z : Erfpachtopzegging) (r : Recht) (g : Object) (l : Bool) (d : Option Erfpachtduur) : Opstalrecht.opzegging ⟨g, some r, l⟩ z d = false ∧ Opstalrecht.opzegging ⟨g, some r, l⟩ z d [z.grond.door] = true ∧ Opstalrecht.opzegging ⟨g, none, l⟩ z = z.geldig ∧
    Opstalrecht.beding ⟨g, some r, l⟩ true = false ∧ Opstalrecht.beding ⟨g, none, l⟩ true = true ∧ (∀ o : Opstalrecht, o.erfpachtregelGeldt .hoofdelijkheid92 = true) := by
  refine ⟨rfl, ?_, by simp [Opstalrecht.opzegging, Opstalrecht.erfpachtregelGeldt], rfl, rfl, fun _ => rfl⟩
  cases h : z.grond.door <;> simp [Opstalrecht.opzegging, Opstalrecht.erfpachtregelGeldt, Tenietgaan.voltooid, h]

/-- **De bevoegdheid geldt alleen voor wie haar kreeg**: mag volgens de akte alleen de eigenaar opzeggen, dan kan de huurder met zijn schuur dat niet. -/
theorem art5_104_alleenEigenaar : let schuur : Opstalrecht := ⟨voorbeeldPerceel, some .huur, true⟩; let z (p : OpzeggerBeperktRecht) : Erfpachtopzegging := { grond := .zonderGrond p, op := 0, tegen := 0 }
    schuur.opzegging (z .hoofdgerechtigde) none [.hoofdgerechtigde] = true ∧ schuur.opzegging (z .beperktGerechtigde) none [.hoofdgerechtigde] = false := by decide

/-- **Loopt een zelfstandig opstalrecht na dertig jaar door, dan kan de eigenaar het zonder reden opzeggen, net als een erfpacht** (art. 5:104 lid 2 met 5:98). Bij een opstalrecht dat aan de huur vastzit, helpt dat artikel hem niet. -/
theorem art5_104_verlengd : let d : Erfpachtduur := { gevestigd := Datum.nr ⟨1996, 3, 1⟩, jaren := some 30 }; let z : Erfpachtopzegging := { grond := .zonderGrond .hoofdgerechtigde, op := Datum.nr ⟨2026, 10, 1⟩, tegen := Datum.nr ⟨2027, 10, 1⟩ }
    Opstalrecht.opzegging ⟨voorbeeldPerceel, none, true⟩ z (some d) = true ∧ Opstalrecht.opzegging ⟨voorbeeldPerceel, none, true⟩ z = false ∧ Opstalrecht.opzegging ⟨voorbeeldPerceel, some .huur, true⟩ z (some d) = false := by decide +kernel

/-- Wat de voormalige opstaller onder zich houdt (art. 5:105 lid 3). -/
@[artikel "5:105" 3]
inductive Vastgehouden where
  | gebouwenWerkenBeplantingen
  | grond
  deriving DecidableEq, Repr

/-- Art. 5:105 lid 3 met 5:99 en 5:100: kan de grondeigenaar dit opeisen zolang de vergoeding openstaat? Het retentierecht omvat alleen de gebouwen, werken en beplantingen. -/
@[artikel "5:105" 3]
def art5_105_kanOpeisen (wat : Vastgehouden) (a : Achterlating) (vorderingEigenaar betaald : Nat) (sinds einde eigenaarSinds : Dag) : Bool :=
  art5_2_kanOpeisen true (match wat with | .grond => .geen | .gebouwenWerkenBeplantingen => .retentierecht (a.retentie vorderingEigenaar betaald sinds einde) (art5_100_opeiser einde eigenaarSinds))

/-- **De opstaller mag zijn huis bezet houden tot hij is betaald, de tuin eromheen moet hij meteen teruggeven.** Een erfpachter houdt ook de grond. Weghalen mag hij alleen wat hij onverplicht bouwde (art. 5:105 lid 2). -/
theorem art5_105_tuin (w : Nat) (s e d : Dag) (hs : s ≤ e) : let huis : Achterlating := { zaken := [{ waarde := w + 1 }], voorWoningbouw := true }
    art5_105_kanOpeisen .grond huis 0 0 s e d = true ∧ art5_105_kanOpeisen .gebouwenWerkenBeplantingen huis 0 0 s e d = false ∧ art5_105_kanOpeisen .gebouwenWerkenBeplantingen huis 0 (w + 1) s e d = true ∧
    magWegnemen none false false true = false := by
  by_cases hd : d ≤ e
  · simp [art5_105_kanOpeisen, Achterlating.vergoeding, Achterlating.teVergoeden, Achterlating.uitsluitingWerkt, Achterlating.retentie, art5_100_opeiser, art5_2_kanOpeisen, Houdtitel.geeftRecht, Retentie.werktTegen, Retentie.magOpschorten, magWegnemen, hd]
  · simp [art5_105_kanOpeisen, Achterlating.vergoeding, Achterlating.teVergoeden, Achterlating.uitsluitingWerkt, Achterlating.retentie, art5_100_opeiser, art5_2_kanOpeisen, Houdtitel.geeftRecht, Retentie.werktTegen, Retentie.magOpschorten, magWegnemen, hd, Nat.not_le.1 hd, Nat.lt_of_le_of_lt hs (Nat.not_le.1 hd)]

end Wetgeving.BurgerlijkWetboek
