import Wetgeving.Rijk.Gemeentewet.H03.Wethouders

/-!
# Gemeentewet, titel VII: overgangsrecht (art. 290–292)

Bron: BWBR0005416, toestand 31 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005416/2024-02-09>
-/

namespace Wetgeving.Gemeentewet

/-- Een besluit dat gold op de dag voordat deze wet in werking trad (art. 290). -/
@[artikel "290" 1, artikel "290" 2, artikel "290" 3]
structure OudBesluit where
  algemeenVerbindend : Bool := false
  inStrijdMetDezeWet : Bool := false
  /-- De dag waarop het is aangepast. -/
  aangepast : Option Dag := none
  /-- Lid 3 en 5: een besluit van gedeputeerde staten over jaarwedden (art. 100 lid 1 of 111 lid 1 van de oude gemeentewet). -/
  jaarwedde : Bool := false
  deriving DecidableEq, Repr

/-- Art. 290 lid 1–3 en 5: geldt het oude besluit op deze dag? `inwerkingtreding`: die van deze wet. Een jaarweddebesluit vervalt direct.
Een voorschrift dat met deze wet strijdt, vervalt na twee jaar als het niet is aangepast; strijd in een ander besluit schaadt niet. -/
@[artikel "290" 1, artikel "290" 2, artikel "290" 3, artikel "290" 5]
def OudBesluit.geldt (b : OudBesluit) (inwerkingtreding dag : Dag) : Bool :=
  let grens := Kalender.jarenLater inwerkingtreding 2
  if b.jaarwedde then decide (dag < inwerkingtreding)
  else !(b.algemeenVerbindend && b.inStrijdMetDezeWet) || decide (dag ≤ grens) || b.aangepast.any (· ≤ grens)

/-- Na de twee jaar helpt aanpassen niet meer: wat vervallen is, moet opnieuw worden vastgesteld. -/
theorem OudBesluit.teLaatAangepast (b : OudBesluit) (i d dag : Dag) (hj : b.jaarwedde = false) (ha : b.algemeenVerbindend = true)
    (hs : b.inStrijdMetDezeWet = true) (h : b.aangepast = some d) (hd : ¬ d ≤ Kalender.jarenLater i 2)
    (hdag : ¬ dag ≤ Kalender.jarenLater i 2) : b.geldt i dag = false := by
  simp [geldt, hj, ha, hs, h, hd, hdag]

/-- Art. 290 lid 4 en 5: gedeputeerde staten mogen jaarwedden van wethouders en secretarissen nog vaststellen, maar alleen over de tijd voor de
inwerkingtreding. -/
@[artikel "290" 4, artikel "290" 5]
def art290_lid4_bevoegd (inwerkingtreding eindePeriode : Dag) : Bool := decide (eindePeriode < inwerkingtreding)

/-- Art. 291: voor wie de verrekening van neveninkomsten (art. 44 lid 5–8 en 66 lid 5–7) niet geldt: wie bij de invoering al zat en sindsdien
zonder onderbreking hetzelfde ambt in dezelfde gemeente vervult. -/
@[artikel "291"]
structure Zittende where
  zatBijInwerkingtreding : Bool
  onderbroken : Bool
  zelfdeAmbt : Bool
  zelfdeGemeente : Bool
  deriving DecidableEq, Repr

/-- Art. 291. Interpretatiekeuze: "zijn ambt" is het ambt van toen; een wethouder die daar burgemeester wordt, verliest de uitzondering. -/
@[artikel "291"]
def Zittende.uitgezonderd (z : Zittende) : Bool := z.zatBijInwerkingtreding && !z.onderbroken && z.zelfdeAmbt && z.zelfdeGemeente

/-- Art. 291 met 44 lid 5–8: de bestemming van een inkomst, met het overgangsrecht. Voor een zittende wethouder valt de regel weg (`none`) voor
de inkomsten van lid 5 en 6; lid 4 staat niet in art. 291 en blijft gelden. -/
@[artikel "291"]
def art291_verrekenen (z : Zittende) (verrekenbaarVolgensArt44 : Nat) : Nat := if z.uitgezonderd then 0 else verrekenbaarVolgensArt44

/-- Wie een keer aftreedt en terugkeert, valt onder de nieuwe regels. -/
theorem Zittende.onderbreking (z : Zittende) (n : Nat) (h : z.onderbroken = true) : art291_verrekenen z n = n := by
  simp [art291_verrekenen, uitgezonderd, h]

/-- Welke regels over geheimhouding op een stuk van toepassing zijn (art. 292). -/
@[artikel "292"]
inductive Geheimhoudingsregime where
  /-- Art. 86 zoals het luidde. -/
  | oudArtikel86
  /-- Hoofdstuk Va: art. 87–89. -/
  | hoofdstukVa
  deriving DecidableEq, Repr

/-- Art. 292: beslissend is de dag waarop de geheimhouding is opgelegd, niet de dag waarop het stuk is gemaakt of wordt verstrekt.
`inwerkingtreding`: die van artikel I van de Wet bevorderen integriteit en functioneren decentraal bestuur. -/
@[artikel "292"]
def art292_regime (inwerkingtreding opgelegd : Dag) (opGrondVanArt86 : Bool) : Geheimhoudingsregime :=
  if opgelegd < inwerkingtreding && opGrondVanArt86 then .oudArtikel86 else .hoofdstukVa

theorem art292_oudBlijftOud (i d : Dag) (h : d < i) : art292_regime i d true = .oudArtikel86 := by simp [art292_regime, h]

end Wetgeving.Gemeentewet
