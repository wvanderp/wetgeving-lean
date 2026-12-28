import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H03.Bekendmaking
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H03.Belangenafweging
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Voorbereiding
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.VoorzieningVervolg
import Wetgeving.Rijk.Mediawet2008.H02.Intrekking

/-!
# De intrekking van een erkenning als besluit volgens de Awb

De Mediawet 2008 zegt wanneer de minister kan of moet intrekken (art. 2.33). Hoe het besluit tot stand komt, wanneer het werkt en hoe een rechter
het tegenhoudt, staat in de Awb: horen (art. 4:8 en 4:9), afwegen (3:4), bekendmaken (3:40 en 3:41), geen schorsing door bezwaar (6:16) en de
voorlopige voorziening (8:81 en 8:85).
-/

namespace Wetgeving.Mediawet2008

/-- Een besluit om een erkenning in te trekken. -/
structure Intrekkingsbesluit where
  /-- De gronden die het besluit zelf noemt. -/
  gronden : List Intrekkingsgrond
  bekendmaking : Awb.Bekendmaking
  /-- De dag die het besluit zelf als ingang noemt. -/
  ingang : Option Dag := none
  /-- Hoe de omroep vooraf is gehoord. -/
  gehoord : Awb.Art4_9_Gelegenheid
  /-- De afweging van belangen; of zij evenredig is, is een oordeel. -/
  afweging : Awb.Belangenafweging
  deriving DecidableEq, Repr

/-- De omroep moet worden gehoord: zij vroeg het besluit niet aan, zal het er niet mee eens zijn, en het steunt op gegevens van anderen. -/
def Intrekkingsbesluit.zorgvuldigGehoord (b : Intrekkingsbesluit) : Bool :=
  Awb.afdeling4_1_2_voldaan (Awb.art4_8_horen { bedenkingenVerwacht := true, steuntOpZijnGegevens := true, nietZelfVerstrekt := true }) {} b.gehoord

/-- De genoemde grond draagt het besluit: zij is er, en de afweging klopt. Bij lid 1 laat de wet geen ruimte om af te wegen (art. 3:4 lid 1 Awb,
slot). Na een evaluatie mag de ingang bovendien niet te ver weg liggen (art. 2.33 lid 3). -/
def Intrekkingsbesluit.draagt (l : Lezing) (d : Dossier) (op : Dag) (b : Intrekkingsbesluit) (g : Intrekkingsgrond) : Bool :=
  b.gronden.contains g && d.grond l op g && (g.verplicht || Awb.art3_4_voldaan b.afweging) &&
    art2_33_lid3_ingangInOrde g b.bekendmaking.dag (b.ingang.getD b.bekendmaking.dag)

/-- Het besluit kan in stand blijven: ten minste één grond draagt het, en de omroep is goed gehoord. -/
def Intrekkingsbesluit.houdtStand (l : Lezing) (d : Dossier) (op : Dag) (b : Intrekkingsbesluit) : Bool :=
  b.zorgvuldigGehoord && b.gronden.any (b.draagt l d op)

/-- Een voorlopige voorziening die het besluit schorst, vanaf de dag van de uitspraak. -/
structure Schorsing where
  uitspraak : Dag
  voorziening : Awb.Voorziening
  deriving DecidableEq, Repr

/-- De schorsing geldt op deze dag (art. 8:85 Awb). -/
def Schorsing.geldt (s : Schorsing) (d : Dag) : Bool := decide (s.uitspraak ≤ d) && s.voorziening.geldt d

/-- De intrekking werkt op deze dag. Bezwaar houdt haar niet tegen, want de Mediawet 2008 geeft het geen schorsende werking (art. 6:16 Awb); een
schorsing door de voorzieningenrechter wel. -/
def Intrekkingsbesluit.werkt (b : Intrekkingsbesluit) (bezwaar : Bool) (schorsingen : List Schorsing) (d : Dag) : Bool :=
  Awb.art6_16_werkt (Awb.art3_40_werktOp .rijk .belanghebbenden (some b.bekendmaking) b.ingang d) bezwaar false &&
    !schorsingen.any (·.geldt d)

/-- De omroep heeft op deze dag een voorlopige erkenning, en daarmee aanspraak op geld (art. 2.29 lid 3) en een plaats in het bestel. -/
def erkend (begin_ : Dag) (b : Option Intrekkingsbesluit) (bezwaar : Bool) (schorsingen : List Schorsing) (d : Dag) : Bool :=
  erkenningLoopt begin_ d && !b.any (·.werkt bezwaar schorsingen d)

/-! ## Stellingen -/

/-- **Eén goede grond is genoeg.** Valt een andere grond weg, dan houdt het besluit stand zolang deze het draagt. -/
theorem eenGrondVolstaat (l : Lezing) (d : Dossier) (op : Dag) (b : Intrekkingsbesluit) (g : Intrekkingsgrond)
    (hg : b.draagt l d op g = true) (hh : b.zorgvuldigGehoord = true) : b.houdtStand l d op = true := by
  have hm : g ∈ b.gronden := by
    simp only [Intrekkingsbesluit.draagt, Bool.and_eq_true, List.contains_iff_mem] at hg
    exact hg.1.1.1
  simp only [Intrekkingsbesluit.houdtStand, hh, Bool.true_and, List.any_eq_true]
  exact ⟨g, hm, hg⟩

/-- Is de afweging onevenredig, dan kan alleen lid 1 het besluit nog dragen. -/
theorem onevenredig_alleenLid1 (l : Lezing) (d : Dossier) (op : Dag) (b : Intrekkingsbesluit) (h : b.afweging.onevenredig = true)
    (hs : b.houdtStand l d op = true) : Intrekkingsgrond.eisen ∈ b.gronden ∧ d.lid1 op = true := by
  simp only [Intrekkingsbesluit.houdtStand, Bool.and_eq_true, List.any_eq_true] at hs
  obtain ⟨_, g, hm, hg⟩ := hs
  cases g <;>
    simp_all [Intrekkingsbesluit.draagt, Intrekkingsgrond.verplicht, Awb.art3_4_voldaan, Awb.art3_4_lid2_evenredig, Dossier.grond]

/-- Een intrekking na een evaluatie die pas na meer dan een jaar ingaat, is niet te dragen. Op de andere gronden mag een latere dag wel. -/
theorem evaluatie_ingangTeLaat (l : Lezing) (d : Dossier) (op i : Dag) (b : Intrekkingsbesluit) (hi : b.ingang = some i)
    (h : Kalender.jarenLater b.bekendmaking.dag 1 < i) : b.draagt l d op .evaluatie = false := by
  simp [Intrekkingsbesluit.draagt, art2_33_lid3_ingangInOrde, hi, Nat.not_le.mpr h]

/-- Alleen bezwaar maken helpt niet: de erkenning is dan op dezelfde dagen weg als zonder bezwaar. -/
theorem bezwaar_schortNiet (begin_ : Dag) (b : Option Intrekkingsbesluit) (s : List Schorsing) (d : Dag) :
    erkend begin_ b true s d = erkend begin_ b false s d := by
  simp [erkend, Intrekkingsbesluit.werkt, Awb.art6_16_geenSchorsing]

/-- Zolang een schorsing geldt, houdt de omroep haar erkenning, maar nooit langer dan de periode zelf. -/
theorem schorsing_houdtErkenning (begin_ : Dag) (b : Option Intrekkingsbesluit) (z : Bool) (ss : List Schorsing) (s : Schorsing) (d : Dag)
    (hs : s ∈ ss) (hg : s.geldt d = true) : erkend begin_ b z ss d = erkenningLoopt begin_ d := by
  have h : ss.any (·.geldt d) = true := List.any_eq_true.mpr ⟨s, hs, hg⟩
  cases b <;> simp [erkend, Intrekkingsbesluit.werkt, h]

/-- Houdt geen schorsing haar meer tegen, dan werkt de intrekking zoals zij was genomen: er is geen nieuw besluit nodig. -/
theorem naSchorsing_werktWeer (b : Intrekkingsbesluit) (z : Bool) (ss : List Schorsing) (d : Dag) (h : ∀ s ∈ ss, s.geldt d = false) :
    b.werkt z ss d = b.werkt z [] d := by
  have : ss.any (·.geldt d) = false := by simpa [List.any_eq_false] using h
  simp [Intrekkingsbesluit.werkt, this]

end Wetgeving.Mediawet2008
