module MainGhost
interface {
    // main is not allowed to be a ghost function.
    ghost function main()
    {
    }
}
