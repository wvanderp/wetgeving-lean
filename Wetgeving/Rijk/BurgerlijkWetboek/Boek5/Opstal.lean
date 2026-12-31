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

/-- Art. 5:101 lid 1 en 2: kan dit opstalrecht bestaan? Afhankelijk zijn kan van een ander zakelijk recht, huur of pacht. -/
@[artikel "5:101" 1, artikel "5:101" 2]
def Opstalrecht.mogelijk (o : Opstalrecht) : Bool := Recht.opstal.mogelijkOp o.opGrond &&
  o.afhankelijkVan.all fun r => (art3_8_beperkt r && r != .opstal) || r == .appartementsrecht || r == .huur || r == .pacht

/-- **Een huurder kan zijn eigen schuur op gehuurde grond in eigendom hebben, een bruiklener niet op deze manier**: art. 5:101 lid 2 noemt alleen huur en pacht. Los opstal kan altijd, op onroerend goed. -/
theorem art5_101_huurderschuur : Opstalrecht.mogelijk ⟨voorbeeldPerceel, some .huur, true⟩ = true ∧ Opstalrecht.mogelijk ⟨voorbeeldPerceel, some .bruikleen, true⟩ = false ∧ Opstalrecht.mogelijk ⟨voorbeeldPerceel, none, true⟩ = true ∧
    Opstalrecht.mogelijk ⟨voorbeeldKraam, none, true⟩ = false := by decide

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

/-- Art. 5:104 lid 2 met 5:87 en 5:88: een opzegging van het opstalrecht. -/
@[artikel "5:104" 2]
def Opstalrecht.opzegging (o : Opstalrecht) (z : Erfpachtopzegging) : Bool := o.erfpachtregelGeldt .opzegging87 && o.erfpachtregelGeldt .opzegtermijn88 && z.geldig

/-- Art. 5:104 lid 2 met 5:91: werkt een beding dat toestemming vraagt voor overdracht? -/
@[artikel "5:104" 2]
def Opstalrecht.beding (o : Opstalrecht) (inAkte : Bool) : Bool := o.erfpachtregelGeldt .toestemming91 && Erfpachtbeschikking.overdracht.bedingWerkt inAkte

/-- **Een opstalrecht dat aan de huur vastzit, is niet apart op te zeggen**, ook niet bij twee jaar achterstand: het volgt de huur (art. 3:7). Hoofdelijk aansprakelijk voor de retributie is men altijd. -/
theorem art5_104_afhankelijk (z : Erfpachtopzegging) (r : Recht) (g : Object) (l : Bool) : Opstalrecht.opzegging ⟨g, some r, l⟩ z = false ∧ Opstalrecht.opzegging ⟨g, none, l⟩ z = z.geldig ∧ Opstalrecht.beding ⟨g, some r, l⟩ true = false ∧
    Opstalrecht.beding ⟨g, none, l⟩ true = true ∧ (∀ o : Opstalrecht, o.erfpachtregelGeldt .hoofdelijkheid92 = true) := by
  refine ⟨rfl, by simp [Opstalrecht.opzegging, Opstalrecht.erfpachtregelGeldt], rfl, rfl, fun _ => rfl⟩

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
theorem art5_105_tuin (w : Nat) (s e d : Dag) (hs : s ≤ e) : let huis : Achterlating := { waarde := w + 1, voorWoningbouw := true }
    art5_105_kanOpeisen .grond huis 0 0 s e d = true ∧ art5_105_kanOpeisen .gebouwenWerkenBeplantingen huis 0 0 s e d = false ∧ art5_105_kanOpeisen .gebouwenWerkenBeplantingen huis 0 (w + 1) s e d = true ∧
    magWegnemen none false false true = false := by
  by_cases hd : d ≤ e
  · simp [art5_105_kanOpeisen, Achterlating.vergoeding, Achterlating.uitsluitingWerkt, Achterlating.retentie, art5_100_opeiser, art5_2_kanOpeisen, Houdtitel.geeftRecht, Retentie.werktTegen, Retentie.magOpschorten, magWegnemen, hd]
  · simp [art5_105_kanOpeisen, Achterlating.vergoeding, Achterlating.uitsluitingWerkt, Achterlating.retentie, art5_100_opeiser, art5_2_kanOpeisen, Houdtitel.geeftRecht, Retentie.werktTegen, Retentie.magOpschorten, magWegnemen, hd, Nat.not_le.1 hd, Nat.lt_of_le_of_lt hs (Nat.not_le.1 hd)]

end Wetgeving.BurgerlijkWetboek
